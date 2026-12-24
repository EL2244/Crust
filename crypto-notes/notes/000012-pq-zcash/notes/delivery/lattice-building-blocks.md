# Lattice building blocks: packed ciphertexts, short clues and signatures that add

With curves, agreeing on a key with a payee puts one 32-byte point on chain. With ML-KEM-1024 it takes a ciphertext of 1.6 kB, and a wallet that scans the chain for its payments must download every one. Most of those bytes carry no message. They are there to give the payee something to multiply by its secret key. Could many payments share them, even when the senders are strangers and every payee has a different key?

They can, at a price. In their private information retrieval (PIR) scheme InsPIRe, [Akhavan Mahdavi, Patel, Seo and Yeo](https://eprint.iacr.org/2025/1352) pack many LWE ciphertexts under one key, replacing all of their bulky parts with a single ring element. That element is computed without reference to the key, so we can have an untrusted aggregator run the same packing across everybody's payments. In batches of 4,096, a wallet then reads 239 or 282 bytes in place of each ciphertext, including its share of the aggregator's proof that it packed correctly. Alternatively, the ciphertexts can stay, and the packing gives a *clue* of under 8 bytes that tells a wallet which ones to fetch.

The price is an address of 24 kB or more, a second message from the sender, and several properties that we would like a wallet to have. Three key holders can stand in for the second message, for wallets that are catching up. Privacy rests on key-dependent Ring-LWE. Our theorems also take a bound on the decoding noise as a hypothesis, which we evaluate from tail inequalities. [A program](../../code/delivery/lattice-building-blocks/prototype/) implements the packing, the aggregator's proof and the cryptographic cores, and gives the sizes and times below.

The rest of this page is more theoretical. It asks how much more of the convenient algebra of curves can be had from lattices. We construct stateless signatures that add, as BLS signatures do, with no trapdoor anywhere, though they are far too large to use. We end with four open questions.

Our proofs are for classical attackers in the random-oracle model, unless a result says otherwise.

## The setting

We work within [the sealed-cell design](../systems/sealed-cell-design.md), one of our designs for a shielded ledger without curves. It builds transactions from identical *cells*, each with two inputs, two outputs and one ciphertext, and proves a cell's value and its spend authority separately. A basic payment is one cell, and blocks are 75 s apart. The sender's *host*, an online computer, builds the cell, and a *device* that keeps only a seed signs it.

The ciphertext has one job, which is to deliver a short *note seed* $k$ from which the payee recovers the note. Wallets find their payments by trying to decrypt every ciphertext ([Chapter 9](../../09-delivery.md) explains the alternatives). We call a wallet that does this a *reader*.

With ML-KEM-1024, an address takes 1.7 kB and a cell 2.4 kB, of which 1,616 bytes are ciphertext: the KEM's own 1,568, and 48 for the wrapped seed and a masked identifier of the address. By the [core-SVP estimate](../../conventions.md#lattices), the lattice instance that we use below is about as hard as that of ML-KEM-768, with which the ciphertext would be 1,136 bytes. Those are the figures to beat.

## Ciphertexts off the chain

### What there is to share

Let $`R=\mathbb{Z}_q[X]/(X^d+1)`$, with $d=2048$ and $q=15\cdot 2^{27}+1$, the prime over which we will prove the packing correct. Put $N=64$, and write $[x]$ for the 32 coefficients of $x$ whose positions are multiples of $N$.

Start with ordinary Ring-LWE encryption. The payee has a short secret $s$ and publishes $b=as+e$, for a public uniform $a\in R$. To send a seed $`k\in\mathbb{Z}_{128}^{32}`$, the sender draws short $r,e_1,e_2$ and publishes

```math
u=ar+e_1\qquad\text{and}\qquad[br+e_2]+\Delta k,
```

with $\Delta\approx q/128$. The payee subtracts $[su]$, which is close to $[br]$, and rounds.

The element $u$ has 2,048 coefficients, and all that the payee wants from it is the 32 numbers $[su]$. One ring element $U$ has room for 64 such sets, because as $i$ runs from 0 to 63, the values $[sX^{-i}U]$ pick out disjoint sets of coefficients of $sU$. So we might hope to replace 64 senders' elements with a single $U$, giving each sender a *slot* $i$. The difficulty is that each slot has its own $s$. The *aggregator* who makes $U$ knows none of these secrets, and must not even learn whose they are.

### One element for every key

Take two slots first. With $N=2$, the bracket keeps the even coefficients, and the automorphism $\tau:X\mapsto -X$ leaves those alone, so $[\tau x]=[x]$. Given two elements $v_0,v_1$ to pack, put $A_0=(v_0+Xv_1)/2$ and $A_1=(v_0-Xv_1)/2$. Then

```math
v_0=A_0+A_1,\qquad v_1=X^{-1}(A_0-A_1).
```

That is still two elements, and we want to be rid of $A_1$. Write $\tau(A_1)$ in small digits $x$, so that $\tau(A_1)\approx\langle g,x\rangle$, where the *gadget* $g$ is the vector of place values. Since $\tau$ does not change the bracket, a payee with a short secret $s$ has

```math
[sA_1]=[\tau(s)\,\tau(A_1)]\approx[\langle g\,\tau(s),x\rangle].
```

The payee cannot publish $`g\,\tau(s)`$, but it can publish it under a mask. Take a public uniform vector $w$, and put

```math
L(s)=ws+g\,\tau(s).
```

Using $L(s)$ in place of $`g\,\tau(s)`$ brings in an unwanted term $[s\langle w,x\rangle]$. We cancel it in advance, by taking $U=A_0-\langle w,x\rangle$. The result is

```math
[sv_0]\approx[sU]+[\langle L(s),x\rangle],\qquad[sv_1]\approx[sX^{-1}U]+[\langle L(s),X^{-1}x\rangle].
```

In the second slot, $\tau(X^{-1})=-X^{-1}$ absorbs the minus sign. This is key switching, as in homomorphic encryption, where [Chen, Dai, Kim and Song](https://eprint.iacr.org/2020/015) apply it after automorphisms to pack LWE ciphertexts under one key into a single ring ciphertext. What matters for us is that $U$ and $x$ were computed with no knowledge of $s$, so the two slots need not use the same one.

For 64 slots we take $\tau:X\mapsto X^{65}$, which has order $N$ and still fixes the bracket, and repeat the step 63 times. Our gadget drops the 10 low bits of a coefficient and splits the rest into two digits, so $w\in R^2$. From any $`v_0,\ldots,v_{N-1}`$, a public computation gives one element $U$ and short $z_i,\epsilon_i$ that satisfy the two *packing identities*

```math
v_i=X^{-i}U+\langle w,z_i\rangle+\tau^{-1}(\langle g,z_i\rangle+\epsilon_i),
```

```math
[sv_i]=[sX^{-i}U]+[\langle L(s),z_i\rangle]+[\tau(s)\epsilon_i].
```

The second holds for every $s$, by Lemma (packing) of Appendix A. Its first term is what the payee computes from $U$, and for a short $s$ its last term is noise. For the middle term, an address holds a switching key $K=L(s)+e_K$ beside $b$. That makes three ring elements, or 23.7 kB.

One obstacle remains. The middle term needs $z_i$, which is too long to keep on chain, so somebody must work out its 32 coefficients while $z_i$ is at hand. The aggregator could do it from $K$, but $K$ names the payee.

### Shifting the key

Since $L$ is linear, a sender can turn $K$ into a key for a different secret. It draws a short $\delta$, and adds $L(\delta)$ and a little noise. The result is a switching key for $s+\delta$, which looks unrelated to $K$. The aggregator uses that, and the sender takes $\delta$ back out afterward. A payment therefore has four steps.

1. **Ticket.** The sender uploads a *ticket*, the pair $u=ar+e_1$ and $K'=K+L(\delta)+e'$. All its short values $r,\delta,e_1,e_2,e'$ are derived from the note seed. Under key-dependent Ring-LWE the ticket is pseudorandom, even to someone who holds the address.

2. **Record.** The aggregator collects a *batch* of tickets and hashes them all to a *salt*. The salt gives a short *weight* $c$ and uniform *dithers* $\eta_i$. The aggregator packs the elements $v_i=cu_i+\eta_i$, 64 at a time. Each packing gives a *record*, which consists of $U$ and the products $P_i=[\langle K',z_i\rangle]$, each taken with that slot's own $K'$. The aggregator's *reply* gives each sender the salt, $U$ and its $P_i$.

3. **Finish.** Write $\mathrm{pad}(x)=[x(X^{-i}U-\eta_i)]$. From the reply, the sender computes the *finish*

   ```math
   y=[c((b+a\delta)r+e_2)]-\mathrm{pad}(\delta)+\Delta k-P_i.
   ```

4. **Read.** The payee subtracts $\mathrm{pad}(s)$ from $y$ and rounds to get $k$.

To see why the last step works, note that $(b+a\delta)r\approx(s+\delta)u$. The packing identity for the secret $s+\delta$ turns $[c(s+\delta)u]$ into $\mathrm{pad}(s)+\mathrm{pad}(\delta)+P_i$, up to noise. The finish removes the last two terms, and leaves $y\approx\mathrm{pad}(s)+\Delta k$.

These formulas leave out rounding. We keep ten bits of each coefficient of $y$, or 40 bytes, and a slot's share of the rounded $U$ is 72 bytes.

The dithers make the digits uniform whatever the other senders upload, so that the noise is predictable. The weight protects a sender who is led to finish one ticket twice. Expanding the finish shows that

```math
y+[\langle K,z_i\rangle]\approx[c(br+e_2)]+\Delta k.
```

If $c$ were the same both times, the right side would repeat. An aggregator could then try every $K$ that it knows, and name the payee as the one for which the left side repeats too. A [short script](../../code/delivery/lattice-building-blocks/packing_demo.py) runs the four steps in a small ring, along with this attack on our scheme without a fresh weight.

### The late check

A wallet often shows whether it accepted a payment. If that bit depends on the secret key, as it does when a crafted ciphertext sits on the edge of decoding, then an attacker can collect such bits and learn the key. We call this a *key oracle*. The usual defense is to re-encrypt: the reader rebuilds the ciphertext from the decoded seed, and accepts only if it matches.

Our reader can rebuild the ticket from $k$, and with it every term of the finish except $P_i$, which depends on 63 other tickets. So it works backward from $y$ to what $P_i$ must have been. It now needs to compare this with the true ticket and product, and neither is on chain.

Instead the chain holds a fingerprint $f_i$ of them: the values of a few random linear forms on $(u,K',P_i)$, drawn after the tickets were committed. The aggregator proves in a *batch argument* that $U$, $P_i$ and $f_i$ were computed correctly, and the reader accepts only if its own values give $f_i$. So when we say that a record is mined, what goes on chain is the batch's elements $U$, its fingerprints and its argument, without the products.

Given a sound argument and a bound on the noise, acceptance then agrees with a test that does not use $s$, so it is no key oracle. Readers must decode only records that the argument covers, since on a false record the oracle returns.

The statement to be proved is ring arithmetic and range checks, with no hash in it, so the argument is cheap. Ours consists of sumchecks over Reed–Solomon commitments. Appendix A proves that each of its rounds has error at most $2^{-128.5}$, counting 20 bits of proof of work. In a batch of 4,096 slots it [takes](../../code/delivery/lattice-building-blocks/prototype/bench.out) 73 bytes and under 1 ms of proving per slot, and 8 ms to verify. In a batch of 1,024 it takes 254 bytes per slot.

### Who finishes, and when

The finish can be made only after the record, so it has to be fitted around the device's signature. We consider four *flows*. We call the first two the *two-message flows*, after the ticket and the finish that their senders send.

**Finish-then-sign.** The host sends its ticket, verifies the record and computes the finish. Only then does the device sign. A host whose randomness is replayed may finish the same ticket on several records, and we prove privacy for up to 11 finishes. A cell is valid only if its record is mined, so an aggregator that withholds a record holds up all of its senders.

**Sign-then-finish.** The device signs first, on a cell that commits to both a ticket and an ordinary ciphertext. The host finishes later, under a signing key of its own, and does not wait for the batch argument. It repacks its 64 slots itself, taking them from a search tree with hashed nodes, in which a ticket has only one place. So the aggregator has only one reply for each salt. It also adds noise that turns each finish into a Module-LWE sample. Privacy then holds over any number of finishes, given Module-LWE with many samples. If the host goes away, the cell can be mined with its ordinary ciphertext, visibly and at twice the fee.

**The holders' flow.** The sender sends one message and leaves. It shares $\delta$ among three stateless key *holders*, whose answers let the aggregator complete the finish. The payee stays private as long as one holder is honest, again given Module-LWE with many samples. The cell is mined with an ordinary ciphertext, which is dropped 1,280 blocks after the record if all three holders answer. So this helps a wallet that is catching up, and does nothing for one that follows the tip of the chain. An address holds two keys, or 47.5 kB, and each holder must prove in zero knowledge that it answered correctly for every slot.

**Mine-then-finish.** In the first two flows, nobody pays for a slot that is taken and never finished. So we also sketch rules under which the cell is mined first, with its ciphertext and fee, and a later finish lets readers skip the ciphertext. If the delivery theorem of sign-then-finish carries over, an honest host's payment to an honest address is credited within 17 blocks. This pays for a cell's first slot, though not for later ones. Nor does it give the sender a reason to finish, since whoever can suppress a finish can void any reward that consensus pays for it.

### What it costs

In place of the ciphertext, a cell has its *delivery data*: the finish, a share of $U$, the fingerprint $f_i$ and a few small fields. These come to 209 bytes in finish-then-sign and 165 in sign-then-finish. Adding the cell's share of the argument for 4,096 slots, a reader downloads 282 or 239 bytes. Sign-then-finish also puts 83 bytes on chain that readers can skip. At 100 payments per second, and if every sender finishes, either flow cuts the whole cell from 2.4 kB to 1.1 kB. [A script](../../code/delivery/lattice-building-blocks/costs.py) computes these figures from the measured arguments, and Appendix B has the details.

![Bytes that a reader downloads per cell against address size. One ciphertext takes about 1,600 bytes with an address under 2 kB. The two packed flows take 282 and 239 bytes with an address of 24 kB. The ticket KEM takes about 150, with addresses of about a megabyte.](figures/lattice-building-blocks-1.svg)

In the figure, each blue bar runs from a cell's delivery data up to that plus its share of the argument. The sealed-cell bar covers the three shorter of that design's four KEMs. Our [ticket KEM](ticket-kem.md) is shorter. Once its proofs are merged and discarded, a reader downloads 137–167 bytes, besides the evidence that the block is valid. It needs no batch argument, because validators can recompute its packing, and the rest of its check moves into the sender's own proof of the payment, at a cost of 510–578 hash calls. It also takes a third message and addresses of 0.5–2 MB.

The argument is 250–350 kB for a whole batch, so packing needs traffic. With one batch in each block, both flows put fewer bytes on chain than ML-KEM-1024 from 2.5 payments per second, and fewer than ML-KEM-768 from about four. The senders also carry a new burden. For each cell a host downloads 0.5 MB in sign-then-finish, and 0.4–1.6 MB in finish-then-sign, depending on the batch.

### Two extensions

**Doing without key-dependent Ring-LWE.** The key $K$ encrypts a function of $s$ under $s$ itself. We can avoid that by switching to a fresh key at each level of a binary tree, which needs only Module-LWE. An address for this *fresh-key tree* holds keys for both sides of every level, and so is much larger. Appendix A gives two rules that the tree needs. Whether the theorems on sign-then-finish carry over to it is open.

**Quantum attackers.** Under five hypotheses, Appendix A sketches a proof that acceptance in sign-then-finish is no key oracle even for an attacker who makes quantum queries to the hashes. The bound reaches 1 at $2^{61.2}$ queries, against our target of $2^{64}$. The corresponding sketch for privacy is vacuous at $2^{64}$ queries on a chain of realistic size. Both cover sign-then-finish only.

## A clue under 8 bytes

At 100 payments per second, scanning the sealed-cell design means reading 15 GB or more per day. Suppose that we leave the ciphertexts on chain, and ask only for a sign of which ones to fetch. This is the detection problem that [Liu and Tromer](https://eprint.iacr.org/2021/1256) solve with a server that works for each wallet, and that our [keyless message detection](keyless-message-detection.md) treats asymptotically. Packing gives another answer: one short public stream that serves every wallet.

A finish with no seed in it is just a value near $\mathrm{pad}(s)$, and two coefficients are enough to recognize that. So we take $N=1024$, which leaves two coefficients in $[x]$, and a gadget with three digits. The finish becomes a 20-bit *tag*, and a slot's share of $U$ is 4.5 bytes. Together they make a clue of 7 bytes.

**Test.** The wallet checks whether a tag is near $\mathrm{pad}(s)$, and if so we call it a *hit*. A uniform tag hits with probability at most $(5/1024)^2\approx 2^{-15.36}$, which at this load is about 200 false hits per day. The test [takes](../../code/delivery/lattice-building-blocks/prototype/bench.out) under a microsecond per cell, plus two hash calls to remove the mask described below.

**Confirm.** The wallet fetches each hit from three servers by PIR, padding the number of its fetches, and then runs a check that does not use $s$. The first test is itself a key oracle, so its result must never show.

**Put a price on a hit.** Anyone who has the address can make tags that hit, and could use them to overflow the padding. So the sender must commit to its tag in advance. The cell then shows the tag under a mask, which depends on a later block hash and on the key that the note pays. To score hits beyond the false rate, an attacker must either pay the wallet notes of a public minimum value, or mine blocks and drop them. Appendix A sketches the proof, for an ideal commitment.

**Share further.** Two or four records can share one $U$, if each has a public *color* and the address holds further keys for each color. The clue falls from 7.0 bytes to 4.7 or 3.6, while the address grows from 31 kB to 94 or 221 kB. With the map that matches cells to slots, and with batches nine-tenths full, the stream takes 7.9, 5.5 or 4.3 bytes per cell.

![A wallet's daily download at 100 payments per second. With one sync per day it is 80, 59 or 49 MB for one, two or four colors. With three syncs it is 87, 66 or 55 MB. Most of each bar is the stream of clues.](figures/lattice-building-blocks-2.svg)

Under honest load, [we compute](../../code/delivery/lattice-building-blocks/costs.py) that a wallet with one key reads 49–87 MB per day in place of 15 GB. The stream itself is 37–69 MB. The rest is PIR fetches, block headers and the cells that carry records, which have no clue. The wallet's own payments come on top. The dashed line is our target of 50 MB, from Appendix A of [our page on the price of not scanning](delivery-and-authority.md). The PIR servers still work for each wallet: each of them passes over 12–19 TB per day to answer its fetches (Appendix B).

This buys detection only. To see its own spends and keep its Merkle paths, a wallet can also read 312 bytes of nullifiers, commitments and digests per cell (Section D.9 of [the sealed-cell design](../systems/sealed-cell-design.md)), which brings its total back up to 2.8 GB per day. And that design's rules let a wallet build payments only after a full scan. The chain itself grows by 166–183 bytes per cell, or 65–69 after pruning. Sending takes three messages. A receipt shows up at least 128 blocks late, which is 2.7 hours, and notes under the minimum value are silently missed.

A host may release one ticket's tag under at most 14 salts, and has to keep that count. The padding also hides less than we would like. It grows in steps with the number of real receipts, so the servers learn that number roughly, and a payer can push it up for free by splitting what it owes into many notes. An attacker who is willing to burn money, on notes that are paid but never credited, can see results of the first test and so learn bits of $s$. Two servers that collude can do the same.

## Limits and trade-offs

**Wallets give things up.** We lose the short address, and whether a transaction is valid now depends on its delivery data. Appendix C goes through ten wallet properties for each scheme. Some of the loss comes with the second message itself. For a class of two-message designs, Theorem (cost of a second message) shows that if senders can also pay with no live peer, and such payments look the same on chain as batched ones, then batching saves essentially no bytes.

**Slots are unpaid.** How to pay for slots and finishes is open, and in the meantime strangers can crowd honest senders out of sign-then-finish. Once an aggregator's batch is full, each junk ticket that it takes and that is never finished sends one honest cell back to its full ciphertext, at twice the fee.

**The host is trusted to deliver.** A malicious host can spoil the delivery of its own user's payment. In sign-then-finish the host also needs a signature scheme with no use count, since its state may be copied or rolled back. [Our stateless hash-based signer](../signing/stateless-hash-signer.md) is one, with signatures of 17 kB that go into the block proof.

**The details matter.** The descriptions above need six further rules, D1 to D6 of Appendix A. None of them adds bytes on chain, but without D3 or D4 the contents of notes can be exposed. Our program covers D1, D4 and part of D5 and D6, and Appendix D says how it tests them.

## Additive signatures without a trapdoor

BLS signatures add: the sum of several signatures on one message verifies under the sum of the keys. The signers keep no state and never speak to each other. Can lattices do the same? Symbols start afresh in this section.

The natural shape is a linear check. Hash the message to a *tag* $`\mu\in\{0,1\}^D`$, and let the tag choose a matrix $`M_{\mu}`$ that is common to everyone. A public key is a vector $`c\in\mathbb{Z}_q^n`$, and a signature is an *opening* of $c$, meaning a short $`\pi_{\mu}`$ with

```math
M_{\mu}\pi_{\mu}=c.
```

Then keys and signatures add. But short preimages are usually found with a trapdoor, and a trapdoor for the common matrix would open everybody's key. We need a signer to make, from a seed alone, one vector $c$ that it can open under all $2^D$ matrices.

We use the matrices of [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401),

```math
M_{\mu}=[\,B\mid A_1-\mu_1G\mid\cdots\mid A_D-\mu_DG\,],
```

where $B$ and the $A_j$ are uniform and $G$ is the binary gadget matrix, of width $w=n\lceil\log_2 q\rceil$. For a shorter string $v$, we write $M_v$ for the corresponding prefix of the matrix. Their sampler finds such a $c$ together with all of its openings, with statistical guarantees, and so for $2^D$ tags it takes time $2^D$. We settle for computational security, and find $c$ and any one opening in time polynomial in $D$.

### One bit

Take $D=1$. Draw two short *pads* $Q_0,Q_1$. They open two unrelated vectors, $U_b=M_bQ_b$. The two matrices differ by $G$ in their last block, and we can use that to close the gap. Let $Z=G^{-1}(U_1-U_0)$ be the bits of the difference, and add $Z$ to the last block of both pads. Then

```math
M_b(Q_b+(0;Z))=U_b+A_1Z-b(U_1-U_0)=U_0+A_1Z
```

for both values of $b$. We have one vector that opens at both tags.

### Many bits

For longer tags, put one of these one-bit keys $S_v$ at every node $v$ of a binary tree, with pads drawn by a PRF, in the manner of [Naor and Yung](https://doi.org/10.1145/73007.73011)'s tree signatures. If each edge from $v$ to its child $vb$ opened the difference $`S_v-S_{vb}`$, then the edges along a path, together with the last node's own opening, would add up to an opening of the root's key.

We can nearly have that, using the *key equation* of [Boneh et al.](https://eprint.iacr.org/2014/356) and of [Gorbunov, Vaikuntanathan and Wichs](https://eprint.iacr.org/2014/897). For any matrix $C$ and any circuit $f$ with values in $`\mathbb{Z}_q^n`$, there is a publicly computable vector $\mathrm{Ev}(C,f)$ such that each input $x$ gives a short $H$ with

```math
(C-x^{\top}\otimes G)H=\mathrm{Ev}(C,f)-f(x).
```

Let $f$ compute a child's $`S_{vb}`$ from a PRF key and the path. The equation then opens $`\mathrm{Ev}-S_{vb}`$. The leftover term $\mathrm{Ev}$ is the same for every node on a level, so we can simply add it into the public key. The whole tree collapses to one linear equation, as follows.

1. Commit to one PRF key for each level, as $E_j=BR_j+K_j^{\top}\otimes G$ for $`j<D-1`$, with $R_j$ binary.
2. The node $v$ at depth $j$ draws its pads $Q_0,Q_1$ uniformly from a box, using $`\mathrm{PRF}(K_{j-1},v)`$. A PRG on the seed gives the root's pads and all the keys.
3. As for one bit, put $`U_b=M_{vb}Q_b`$, $Z=G^{-1}(U_1-U_0)$, $`S_v=U_0+A_{j+1}Z`$ and $O_b=Q_b+(0;Z)$. Then $`M_{vb}O_b=S_v`$ for both bits $b$.
4. Let $`f_j(K,v,b)=S_{vb}`$ and $`\mathrm{Ev}_j=\mathrm{Ev}([E_j\mid A_1\cdots A_{j+1}],f_j)`$. Split the vector $H$ for the input $(K_j,v,b)$ into the rows $H^K$ that belong to the key and the rows $H^A$ that belong to the path.
5. The edge from $v$ to $vb$ is $`W_{vb}=O_b+(R_jH^K;H^A)`$, and the key equation gives $`M_{vb}W_{vb}=S_v+\mathrm{Ev}_j-S_{vb}`$. On the last level the edge is just $O_b$.
6. Draw a binary $r_0$, and publish $`c=S_{\text{root}}+\sum_j\mathrm{Ev}_j+Br_0`$. The signature is $`\pi_{\mu}=\sum W+(r_0;0)`$, where the sum runs over the edges on the path $\mu$, padded with zeros. It telescopes to an opening of $c$.

[Brakerski, Garg and Tsabary](https://eprint.iacr.org/2020/1168) use the same schedule, of one committed PRF key per level, to extend a zero-knowledge proof from one statement to many.

### Why it is secure

Signatures with a common prefix share edges, so we must show that they do not give the tree away.

**Theorem (ideal openings).** Let $\lambda$ be the security parameter, let $D\ge 2$, and let the PRF keys have $\kappa$ bits. Take the radius of each box to be $`2^{\lambda}\,\mathrm{poly}`$ times the size of what it hides. Then $c$, the public $E_j$ and any $T$ openings look like uniform values with independent, uniform short preimages of $c$, even given a trapdoor for $B$. The advantage is at most

```math
\mathrm{PRG}+(D-1)\,\mathrm{PRF}+(8TD+D\kappa w+5)\,2^{-\lambda},
```

where $\mathrm{PRG}$ and $\mathrm{PRF}$ are advantages against those two primitives.

Appendix A has the exact statement and its proof. The idea is to work down from the root. Suppose that the pads at depth $j$ are truly random. The rest of a node depends on them only through $U_0$ and $U_1$, so $Q_b$ is still uniform among the preimages of $U_b$ in its box, and it is wide enough to drown $R_jH^K$. We can therefore resample each edge that is used, knowing only what it must open. Now $R_j$ occurs only in $E_j$, which is close to uniform by the leftover hash lemma. That leaves $K_j$ only in calls to the PRF, so the next level's pads can be made truly random too. The root's pads need no PRF key, so the argument is not circular. On the last level, a wider pad drowns the other edges and $r_0$, and $r_0$ then makes $c$ uniform.

For unforgeability, guess the forged tag $`\mu^{*}`$ among the hash queries, and set $`A_j=A'_j+\mu_j^{*}G`$, so that $`M_{\mu^{*}}`$ is a given SIS instance. Let $\sigma$ be a forgery for keys $c_i$ with small weights $t_i$, so that $`M_{\mu^{*}}\sigma=\sum t_ic_i`$. Each key is *registered* with a proof of knowledge, from which we extract a way to open the attacker's keys. So we know an opening $\pi_i$ of every $c_i$, and $\sigma-\sum t_i\pi_i$ is a short vector in the kernel. Either it is nonzero and solves SIS, or the forger has predicted an opening that it never saw, which the theorem makes unlikely.

### What follows

We get deterministic, stateless multi-signatures in one round, from SIS, a PRF, a random oracle and an extractable registration proof. If aggregates need not be merged again, weights hashed from the list of keys can replace registration. A key can also be hidden by shifting it to $c+Br$, provided that the tag covers the shifted key and that $c$ is opened at that tag nowhere else. And there are threshold signatures with no dealer, whose policy is checked inside a spend proof, and binding signatures for value commitments made by strangers.

A second scheme, the *ladder*, runs the same key schedule on a chain of SIS hashes related to those of [Abram, Malavolta and Roy](https://eprint.iacr.org/2025/336). It has one matrix for all keys and all tags. So even signatures on *different* messages merge by integer addition and come apart by subtraction, for registered keys and up to a total weight fixed at setup. Appendix A states and proves these results, and [a script](../../code/delivery/lattice-building-blocks/signature_demo.py) runs both schemes at toy size, along with attacks on the tree when its rules are dropped.

They are results about what is possible in principle. Openings grow exponentially with the depth of the circuit that evaluates the PRF, so we need SIS with a subexponential norm bound, $2^{n^{\epsilon}}$, except in one variant that asks only for unforgeability. With SHAKE256 as the PRF we estimate a signature of the tree at $2^{59}$ bits, and making one would take more work than finding a collision in the tag hash (Appendix B). Practical sizes are known for *synchronized* signers, who sign once in each time period, as in Lemur+ of [Lin et al.](https://eprint.iacr.org/2026/2054)

## Four open questions

Here are four more things that we would like from lattices, and can neither build nor rule out. Appendix A gives our partial results.

**Is there a purely algebraic batch argument?** With pairings, [Waters and Wu](https://eprint.iacr.org/2022/336) prove $k$ statements at once by summing commitments and checking quadratic equations, with cross terms supplied by the public string. A lattice analogue would publish *hints*, short preimages like those in the constructions of [Albrecht et al.](https://eprint.iacr.org/2022/941) and of [Wee and Wu](https://eprint.iacr.org/2022/1515).

We prove a lower bound on size for one way of doing this. Suppose that the commitments add in $`\mathbb{Z}_q^n`$, and that the verifier makes one fixed quadratic check with a short certificate of total width $M$, allowing slack in its norm. Suppose also that security is proved by hiding, in the public string, one slot on which the argument is statistically sound. Then the batch size is at most $k=\tilde{O}(n\log_2 q\cdot M)$, under the conditions of Theorem (batch size) and its corollary.

The concrete bound behind this is Theorem (planted rows). At the smallest size in Appendix A it takes effect from $k=2^{32}$, or from $2^{20.4}$ when the relation hidden in the string has rank 1, in that theorem's sense. For comparison, a block of 75 s at 50,000 payments per second would hold $2^{21.8}$ cells.

The bound leaves room for $n\approx M\approx\sqrt{k}$. For a class of schemes that plant only one secret in the string, Theorem (one planted secret) takes that room away, since $M$ must then grow linearly with $k$. With several planted secrets the room remains. Neither result covers tight norm checks, or soundness that is only computational. The same counting shows that long lattice vector commitments with a linear commitment, a linear check and slack in the norm cannot be binding across different sets of positions (Theorem (subvector commitments)).

**Can a certificate that a commitment holds a bit survive many shifts?** We would like anyone to be able to shift a commitment and refresh its public certificate, without a recursive proof, so that the new pair cannot be linked to the old. When the certificate consists of short preimages, each such hop tends to make them longer. Our page on [growth under rerandomization](../zero-knowledge/lattice-rerandomisation-growth.md) treats this for statistical unlinkability. If unlinkability need only be computational, must such a certificate's modulus still grow with the number of hops?

**Can uploads be compacted with one message and no key holders?** Each flow above needs either a second message or the holders. Ideally senders would upload once, and a public computation would shrink their uploads to a shared header and one short value each. Each short value must cancel a term that depends on the header, and so on uploads that its sender never saw.

**Can owners jointly delete their entries from a public list, unseen?** Each should send one short message, and nobody should learn which entries went. Theorem (candidates) shows that if all other owners may be corrupt, a scheme that works within small buckets must keep spare positions.

There is also weak evidence that the strongest version is hard to build. Suppose that the list shrinks by exactly the number of deletions, that the survivors post nothing and can compute their new positions, that uploads are sublinear in the list, and that privacy holds when all but two entries are corrupt. Theorem (implication) turns such a scheme into a correlation generator: seeds that a constant number $n$ of parties can expand, each alone, into many elections of one secret leader, secure against $n-2$ corruptions. We do not know whether that can be built without obfuscation for $n\ge 4$.

## Appendix A. Statements and proofs

Throughout, $Q_H$ counts oracle queries. A *filler* is a dummy upload, which delivers nothing. *Grinding bits* are a proof of work on a verifier's challenge. A theorem holds *given witnesses* if it takes the witness of each accepted proof as handed over.

### Assumptions

No construction here needs a trusted setup. The public values are uniform, or expanded from a public seed. In the second case the seed is a constant, fixed independently of the oracles, and the expansion is a random oracle with a domain of its own and uniform outputs, so even the ladder uses one. The reductions write their instances and trapdoors into its values before the run. That adds nothing to the bounds, for classical or quantum queries, and $Q_H$ does not count these queries.

**Key-dependent Ring-LWE.** The switching key $K$ is an encoding of $`g\,\tau(s)`$ under $s$ itself, so packing needs a circular-security assumption. [Menon and Wu](https://eprint.iacr.org/2024/270) make one for the packing in YPIR, as do Akhavan Mahdavi, Patel, Seo and Yeo in [InsPIRe](https://eprint.iacr.org/2025/1352) and [ReinsPIRe](https://eprint.iacr.org/2026/1934). We use two variants.

- *With real encodings,* $as+e$ looks uniform even beside the real $K$. Long-term keys use this.
- *With uniform encodings,* $K$ looks uniform too. The shift $\delta$ of each payment uses this.

In our instance, each coefficient of a secret or an error is the difference of two uniform bits, and all users share $(a,w)$. We have no reduction from plain Ring-LWE. We size both variants as plain Ring-LWE, as YPIR and ReinsPIRe do theirs. By the core-SVP estimate of the primal attack, [we compute](../../code/delivery/lattice-building-blocks/sizes.py) a BKZ block size of 654, against 624 for ML-DSA-65. That target is what fixes the degree at 2,048, since degree 1,024 would give only 255.

**Module-LWE with many samples** masks repeated finishes. Its dimension is 384, from rank 12 over a ring of degree 32. At the Gaussian noise of sign-then-finish, of deviation about $2\cdot 10^5$, the same estimate gives block size 649. Rank 12 is the largest that fits, because each unit of rank takes five of the 63 free positions in the weight. The holders' flow uses the same rank with noise uniform on $[-2^{19},2^{19})$, for which [we compute](../../code/delivery/lattice-building-blocks/holders.py) block size 720. These estimates are for the primal attack. With many samples the [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms [also apply](../../conventions.md#the-two-formulas), and [we evaluate](../../code/delivery/lwe-diversified-addresses/many_samples.py) their published formulas with unlimited samples. Even with ideal quantizers, the coded BKW of [Guo, Johansson and Stankovski](https://eprint.iacr.org/2016/310) takes $2^{356}$ and $2^{373}$ operations on the two instances, and Arora–Ge more than $2^{5400}$, against $2^{190}$ for block size 649.

**The holders' flow** also uses Ring-LWE, a CCA-secure KEM, and zero-knowledge arguments for circuits.

**The signatures** use SIS and LWE, as in Assumptions 3.11 and 3.12 of [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401), with a PRG and a PRF. Where a statement says so, they also use an extractable registration proof, a collision-resistant hash, a PRF in NC1 or a non-interactive key exchange (NIKE).

### Delivery

The delivery proofs share a pattern. We first show that a reader's verdict agrees with a check that uses no secret key. An honest finish passes that check, so it is delivered, and anyone who is shown the seed can run the check too. The secret key is then no longer needed to answer an attacker's decryption queries. So the lattice assumptions let us replace the address's $b$, the ticket and the finish by uniform values, which gives privacy. That step needs the keys to stay secret, so in the privacy games below no honest wallet is corrupted along the way.

These theorems are stated for any batch argument that meets Assumption (argument), and Theorem (batch argument) proves that ours does. Theorem (holders) takes Assumption (five arguments) instead, which also asks for knowledge-sound and zero-knowledge arguments for circuits. The theorems also take a bound on the decoding noise as a hypothesis. For each scheme we derive that bound from tail inequalities, in a sketch, and evaluate it by a script. Where an ordinary ciphertext is sent as well, privacy also rests on its KEM. For supply integrity and spend authority we rely on the sealed-cell design.

The clue's ledger rules need more: proof of work, and three servers of which at most one is bad. For each *window*, the span of blocks that a wallet reads at once, they pad the fetches with 60 spare rows. The privacy proof counts the hits that slots in dropped blocks might give against this margin, and its bound loses a factor of 8 for each window in which the margin runs out. Take a one-day window at 100 payments per second. [We compute](../../code/delivery/lattice-building-blocks/costs.py) that a miner with about a sixth of the hash power, dropping blocks of ordinary size, leaves the proof no margin. With fuller blocks, a smaller miner does.

**How holders finish.** The sender shares its shift as $\delta=\sum_h\delta_h$, and the aggregator needs $\mathrm{pad}(\delta_h)$ from each holder $h$. But a stateless holder can be asked about one upload under any number of salts, and bare pads would be linear equations in $\delta_h$. So each holder masks its answer with a Module-LWE sample, and the sender arranges in advance for the masks to cancel.

To do so, the sender adds a full ring element to its upload,

```math
t=br+e_2+\delta u+\Delta k+\mathrm{enc}(\rho),
```

where the seed now has 4-bit symbols and $\Delta\approx q/16$. Here $\rho=\sum_h\rho_h$ is a second secret, which $\mathrm{enc}$ places in the coefficients that $[\cdot]$ ignores. The shares $(\delta_h,\rho_h)$ go to holder $h$ under its KEM key. The salt gives a uniform vector $\alpha$, and a weight $c$ made from the digits of $\alpha$, so that $[c]=1$ and $[c\cdot\mathrm{enc}(\rho)]=\langle\rho,\alpha\rangle$. Holder $h$ repacks the batch and answers

```math
\mathrm{pad}(\delta_h)+\langle\rho_h,\alpha\rangle+e_h,
```

whose mask is a fresh Module-LWE sample for each salt. Subtracting the answers and $P_i$ from $[c\cdot t]$ cancels $\rho$, and leaves the finish.

Each holder proves in zero knowledge that its answer is the prescribed one.

### Delivery rules

**Notation.** We take several things from Section A.6 of [the sealed-cell design](../systems/sealed-cell-design.md).

- An address has a payee key $pk$, a *body*, and a fingerprint $fp$ that hashes both. The body holds a diversifier $dv$ (written $d$ there), a tag $sg$ that marks $dv$ as issued, the encryption key and version fields. An address is *payable* if its fingerprint checks and it suits the network and its current rules.
- An output has a label $ad$, a note commitment $cm$, an encrypted value $hdr$, and the diversifier under a mask, $dx$. The test *Open* checks that a note key opens $cm$ and $hdr$, and *In* is that design's whole test of an incoming ciphertext.
- A wallet's addresses fall into eight *address groups* (the scopes of its wrapped ML-KEM), and the addresses in a group share one lattice key.

The *entry* $\mathcal{E}$ of an address group is its public lattice key. This is $(b,K)$, or its extension to several colors, or to two keys in the holders' flow. There are $n_W$ group keys in all, and at most $n$ slots in a batch.

Where a classical theorem gives the adversary all keys, these are independent draws, or a random oracle expands them from distinct honest inputs, as in our program, and then the inputs may be shown too. If a PRF derives them instead, its own key stays hidden and the bound gains the PRF's gap, since the failure can be tested from the derived keys and the oracle queries.

$G$ and $H$ are random oracles, with a separate domain for each use, and $H$ has 32-byte outputs. Both read an identifier of the parameter set (the sizes, $a$, $w$ and the samplers). $Q_H$ counts honest parties' queries too. "Off collisions" means that no two queried inputs of $H$ have the same output. In the two-message flows we put $hs=H(\mathcal{E})$, and the note key is hashed from the seed $k$. We write $\mathrm{Tk}(k)$ for the ticket rebuilt from the address, the label and the seed.

Now for the rounding that the main text left out. Put $G'=(q-1)/1024$ and $\Delta=8G'$, and let $\mathrm{hi}(x)=\lfloor x/G'\rfloor$ keep ten bits of a coefficient. The product is rounded to $`\bar{P}_i=\mathrm{hi}(P_i+\zeta_i)`$, where $\zeta_i$ is a uniform dither from the salt. Let $\omega$ be the finish before $P_i$ is subtracted, with a dither $G(\mathrm{salt},i)$ of its own included. What goes on chain is

```math
y=\mathrm{hi}(\omega)-\bar{P}_i\bmod 1024.
```

A *word* is a 31-bit integer that stands for an element of $`\mathbb{Z}_q`$, and it is *canonical* if it is below $q$. We split words into digits whose radices multiply to $q-1$. This makes the digits of a uniform word exactly uniform, but leaves one word with no digits, the *stop word*. For $\mathrm{hi}$ and other unsigned splits, the stop word is $q-1$.

A *disclosure* is a payer's proof that it delivered a payment. It consists of the address, the entry and the seed.

Each of the six rules closes a gap that the descriptions in the main text leave open. They refer to the full algorithms, which follow.

**Rule D1 (clue: the reply is tied to the record).** The sender computes its tag from a $U$ that the aggregator sends in its reply. If that $U$ were false, the cell would be valid and paid, yet never confirmed. So the sender must check the reply against the chain.

Let $m$ be the number of colors. The elements $U$ of a batch are the leaves of a hash tree, whose leaves and nodes are hashed in separate domains. A leaf is $H(\mathrm{leaf};j,U_j)$, with its index. Put

```math
id_0=H(\mathrm{salt},m,\mathrm{root}),\qquad id=H(id_0,\text{root of the tag commitments}),
```

where the commitments are those of the clue's ledger rules. A sender or a filler releases its tag only if all of the following hold.

1. The color and slot tests of the clue's finish pass.
2. The $id$ under the block header equals the one computed from the salt, $m$ and $U$ that gave the tag, with $U$ at index $\lfloor i/(Nm)\rfloor$.
3. The slot's 16-byte check value under that header equals the sender's own. This value hashes $id$, $i$, the ticket's digest $h$, $f_i$ and $P_i$.

The key-free check refuses a stop word exactly where the sender stops.

Given the batch argument, a released tag is then the one that the key-free check computes.

*Proof.* Exclude collisions, and digests that are used before the oracle has returned them. Then $id$ fixes $(\mathrm{salt},m,\mathrm{root})$. Going down the tree, each node has one preimage, and a leaf's hash can match only a leaf. So the path ends at a leaf of the chain's tree, and since the index is hashed, $U$ is the chain's. Given the batch argument, $id$ also fixes the chain's $h$, $f_i$ and $P_i$. So the check value at $(id,i)$ has one target, which another input meets with probability $2^{-128}$ per query. The tag reads nothing else but the seed, the label, the address and the entry, and D4 fixes the entry. ∎

**Rule D2 (holders: no aimed stall at the stop word).** A batch whose final rounding meets the stop word has no witness, and the aggregator finds this out only after all the holders have answered. Without this rule, a sender could aim for that with a ticket that has $K'=0$.

Let $W$ be $[c\cdot t]$ less the holders' answers, and let $\gamma=(q-1)/32$. The value that goes on chain is the quotient by $\gamma$ of $W-P_i+\zeta_i+\gamma/2\bmod q$. Here $\zeta_i$ is a further uniform stream from the salt, which the reader subtracts. The salt hashes a 32-byte nonce, which is drawn at random after the list of uploads closes. Then each word is the stop word with probability $1/q$, unless the nonce was guessed, which has probability $2^{-256}$ per query.

*Proof.* Unless the nonce was guessed, nobody queried the salt before the uploads were fixed. So $\zeta_i$ is uniform given the uploads, the salt and its other streams, and these fix $P_i$ and the one provable $W$. ∎

**Rule D3 (holders: seed expansion).** The holders' seeds, and the randomness for encrypting to their KEM keys, are outputs of an extendable-output function, and no call of its permutation releases more than the rate.

This is what lets the theorems treat them as oracle values. If more were released, holders who pooled their outputs would learn most of an invertible state that contains the note seed.

**Rule D4 (address test).** An entry is large, so a sender may fetch it from a server. Without a test, a server that knows the address could hand over a false entry, and so both read the payment and *strand* it, leaving it valid on chain but invisible to the payee.

The body of an address therefore holds $H(\mathcal{E})$, which puts it under $fp$. In the holders' flow the body also holds a bit for "no entry". The test *Pay* checks three things: that the address is payable under the rules of the block's branch, that the fetched entry hashes to the value in the body, and that all of the entry's words are canonical. An entry with colors is hashed as a tree whose leaves name their level and color bits, and the sender opens the leaves for its own color.

Senders' hosts and the verifiers of disclosures run Pay. A device checks only that the address is payable, so a malicious host can strand a payment until it is delivered again. A device that recomputes an upload of the holders' flow runs all of Pay.

A false entry passes Pay under an honest body with probability at most $Q_Hn_W2^{-256}$, since it is a second preimage. For a tree, argue as in D1. A body that is checked only against the first 16 bytes of $fp$, which are all that a sealed-cell address carries, costs $Q_H2^{-128}$ for each target.

The last two rules keep a payer from proving a delivery that the payee never credits. Both start from *Disc*, the tests that are common to every disclosure: Pay passes, the full $fp$ is one that the payee showed, the output is the cell's paying output, and the block is validated.

**Rule D5 (finish-then-sign: disclosure list).** The verifier runs Disc, and checks that the record is mined and that its $id$ is the signed one. It then runs the five tests of the flow's key-free Check, defined below. These are the reader's own tests, except for the test of the address group, which the shown $fp$ implies.

**Rule D6 (sign-then-finish: disclosure list and stop).** A transaction in this flow has a *thin* version, with the finish, and a *full* version, with the ordinary ciphertext. The verifier runs Disc, and checks that the disclosed version is the mined one. For the full version it then uses the sealed-cell design's disclosure.

For the thin version it runs the flow's batch tests and its key-free check Chk, both defined below. It reads $dv$, $sg$, $pk$, $hs$ and $\mathcal{E}$ from the address, tests that $dx$ masks that $dv$ under $(k,ad)$, and takes the values $f^l$ of the linear forms only from the input on which the argument was verified. Theorem (key-free acceptance) shows that this list suffices.

Validators test that every coefficient of $y$ is below 1024. When $\omega$ has a stop word, senders and fillers stop, and readers refuse. If only readers refused, they would miss an honest finish with probability about $32/q$. If only real payments stopped, stopping would mark them. Fillers in finish-then-sign stop in the same way.

A disclosure that passes implies credit for wallets that read every cell themselves, starting from before the payment. These are levels B and S in Section D.6 of [the sealed-cell design](../systems/sealed-cell-design.md). The two-message flows have no counterpart of its level D, in which a server scans on the wallet's behalf.

**The roster test.** In the holders' flow, validators also check that the *roster* of holders named by each listed cell, and by the record, is the one fixed by the cell's anchor (the state of the chain that the cell is proved against).

### Delivery proofs: packing, the argument, finish-then-sign and the clue

#### Notation

The same packing serves two schemes. Let $C=d/N$ be the number of coefficients that $[\cdot]$ keeps, so that $\tau:X\mapsto X^{1+2C}$. Finish-then-sign has $C=32$ and $N=64$, and the clue has $C=2$ and $N=1024$. The bracket projects onto the subring $`R_C=\mathbb{Z}_q[X^N]`$, which $\tau$ fixes. It is $R_C$-linear, and $[X^a]=0$ for $`0<|a|<N`$. A batch has $n$ slots in records of $N$, and in an exponent we read a slot's number modulo $N$.

A *split* has radices $`(\beta_0\mid\beta_1,\ldots,\beta_{\ell})`$ whose product is $q-1$, and the gadget $`g_t=\beta_0\cdots\beta_{t-1}`$. It writes $`y\in\mathbb{Z}_q`$ as $\langle g,x\rangle+\rho$, with digits $`x_1,\ldots,x_{\ell}`$ and a remainder $\rho$ of radix $\beta_0$. Apart from the stop word, this is a fixed bijection onto the product of the ranges $[-\beta_t/2,\beta_t/2)$. The radices are $(1024\mid 1536,1280)$ for finish-then-sign and for joining colors, and $(256\mid 256,192,160)$ for the clue. The vector $w$ has $\ell$ entries. An aggregator that meets a stop word steps a counter in the salt and starts again.

To *round* a word is to clear its low 13 bits and add 4096, so the error lies in $[-4096,4096)$. In the two flows, $q-1$ is a stop word for the rounding of $B_0$, and we count it with those of the packing. An element is *short* if its coefficients are independent differences of two uniform bits.

Our bounds are in terms of *gaps*, the differences between a test's acceptance probabilities in two worlds. We write $`\mathrm{KD}_{\mathrm{r}}`$ and $`\mathrm{KD}_{\mathrm{u}}`$ for the gaps against key-dependent Ring-LWE with real and with uniform encodings, and $`\mathrm{RL}_j`$ for the gap against Ring-LWE with $j$ samples, all for short secrets and errors. $\mathrm{PRF}$ is the total gap over all uses of PRFs. A game has $n_C$ challenges, and $Q_H\le 2^{128}$.

#### Packing

With two slots, we began by taking a sum and a difference. With $N$ slots that becomes a Fourier transform, whose roots of unity are powers of $X$. Key switching then removes the transformed elements one at a time, starting from the last, and each removal leaves a correction in the element before.

**Pack.** Let $k_j=(1+2C)^{-j}\bmod 2d$, and transform the inputs to

```math
A_j=N^{-1}\sum_iX^{ik_j}v_i\qquad(0\le j<N).
```

Put $`B_{N-1}=A_{N-1}`$. For $j=N-1,\ldots,1$, split each coefficient of $\tau(B_j)$ and pass on the correction:

```math
\tau(B_j)=\langle g,x^j\rangle+\rho^j,\qquad B_{j-1}=A_{j-1}-\langle w,x^j\rangle.
```

The outputs are

```math
U=B_0,\qquad z_i=\sum_{j\ge 1}X^{-ik_{j-1}}x^j,\qquad\epsilon_i=\sum_{j\ge 1}X^{-ik_{j-1}}\rho^j.
```

**Lemma (packing).** (a) If no stop word is split, both packing identities hold, the second for every $s$.

(b) Let $v_i=v_i^{\circ}+\eta_i$, where the $v_i^{\circ}$ are fixed and the $\eta_i$ are independent and uniform in $R$. Extend the split to its stop word in any fixed way. Then $`B_0,\ldots,B_{N-1}`$ are independent and uniform. Given that no stop word is split, $U$ and all the coefficients of all the $x^j$ and $\rho^j$ are independent and uniform on their ranges.

*Proof.* (a) Since $2C\ge 4$ is a power of two, the powers of $1+2C$ modulo $2d$ are the $N$ classes $1+2Ct$. So $\sum_jX^{ak_j}=X^a\sum_t\psi^{at}$, where $\psi=X^{2C}$ and $\psi^{N/2}=-1$. For $`0<|a|<N`$, write $a=2^ea'$ with $a'$ odd. Moving $t$ by $N/2^{e+1}$ negates the sum, so it is zero. Hence the transform inverts as $v_i=\sum_jX^{-ik_j}A_j$. Hence also $[\cdot]=N^{-1}\sum_j\tau^j$, which is invariant under $\tau$.

Now substitute $`A_{j-1}=B_{j-1}+\langle w,x^j\rangle`$ and $`X^{-ik_j}B_j=\tau^{-1}(X^{-ik_{j-1}}\tau B_j)`$ for $j\ge 1$. Since $k_0=1$, this gives the first identity. For the second, multiply by $s$ and use $`[s\,\tau^{-1}y]=[\tau(s)y]`$.

(b) The map $v\mapsto A$ is a bijection of $R^N$, by (a). So is $A\mapsto B$, because it is triangular: $`B_{j-1}-A_{j-1}`$ is a function of $B_j$. For the digits, note that $\tau$ permutes coefficients up to sign, that avoiding the stop word is a condition on each word separately, and that the split is a bijection onto a product. ∎

The main text said that a finish is $\mathrm{pad}(s)+\Delta k$ up to noise. Here is that noise exactly.

**Lemma (residual).** Let slot $i$ hold an honest ticket $(u,K')$, and put $s'=s+\delta$. Let pad be computed from a rounded element $U-\theta$. Then

```math
[c((b+a\delta)r+e_2)]-\mathrm{pad}(\delta)-P_i=\mathrm{pad}(s)+\nu_i,
```

where

```math
\nu_i=-[\langle e_K+e',z_i\rangle]+[\tau(s')\epsilon_i]+[s'X^{-i}\theta]-[c\,(s'e_1-er-e_2)].
```

*Proof.* We have $(b+a\delta)r+e_2=s'u-(s'e_1-er-e_2)$ and $K'=L(s')+e_K+e'$. The second packing identity, for the secret $s'$ and the element $v_i=cu+\eta_i$, gives

```math
[cs'u]=\mathrm{pad}(s')+[s'X^{-i}\theta]+P_i-[\langle e_K+e',z_i\rangle]+[\tau(s')\epsilon_i].
```

The claim follows because pad is linear. ∎

How many times can one ticket be finished? The privacy proofs will replace $(b+a\delta)r+e_2$ by a uniform element $t$, so that each finish is masked by $[ct]$. This is a linear combination of the $N$ components of $t$ over $R_C$, and the masks are independent for as long as the weights are linearly independent. An attacker can choose its salts from all that it has queried, so we need *every* small set of weights to be independent.

**Lemma (weights).** Let $c^{(1)},\ldots,c^{(Q)}$ be independent short weights, either all *free* (left as drawn) or all with $[c]$ replaced by 1. Let $p_0=\Pr[f(\varpi)=0]$, for a short polynomial $f$ with $C$ coefficients and a root $`\varpi\in\mathbb{F}_q`$ of $Y^C+1$. Except with probability

```math
\varepsilon_W=CQ^{\kappa}p_0^{\,N+1-\kappa},
```

the map $`t\mapsto([c^{(j)}t])_{j\in J}`$ is onto $R_C^J$ for every set $J$ of at most $\kappa$ indices. When this holds, and $t$ is uniform and independent of the weights, $\kappa$ values $[c^{(j)}t]$ at distinct, adaptively chosen indices are independent and uniform.

*Proof.* Write $`t=\sum_{a<N}X^at_a`$ and $`c=\sum_{a<N}X^{-a}c_a`$ over $R_C$. Then $[ct]=\sum_ac_at_a$, where $c_0=[c]$ and the drawn $c_a$ are independent and short. Since $2C$ divides $q-1$, evaluation at the roots gives $`R_C\cong\mathbb{F}_q^C`$. The map is onto exactly when, in each of these $C$ factors, the vectors $`(c_a^{(j)}(\varpi))_a`$ for $j\in J$ are linearly independent.

A drawn entry of such a vector is the difference of two independent copies of one variable, so by Cauchy–Schwarz its likeliest value is 0. The roots are odd powers of one another, so that value has probability $p_0$ in every factor.

In a minimal dependent set, the vector of largest index lies in the span of at most $\kappa-1$ earlier ones. In such a subspace, $N+1-\kappa$ coordinates are fixed by the others. The same count holds when $c_0=1$, since that slice of the subspace is affine, of dimension at most $\kappa-2$ in $N-1$ coordinates. Now take a union over the factor, the last index and the largest allowed sets of earlier indices, which make at most $CQ^{\kappa}$ choices.

For the adaptive claim, condition on the earlier values. Then $t$ is uniform on a coset, which the next form maps onto $R_C$. ∎

Take $Q=2^{128}$. For $C=32$, [we compute](../../code/delivery/lattice-building-blocks/bounds.py) $p_0=2^{-30.30}$, so $\varepsilon_W\le 2^{-223}$ at $\kappa=11$. For $C=2$, the equation $f_0+f_1\varpi=0$ with $\varpi^2=-1$ forces $f=0$, so $p_0=1/4$ and $\varepsilon_W=2^{-229}$ at $\kappa=14$. One more finish would raise these bounds to about $2^{-65}$ and $2^{-99}$.

#### The batch argument

The aggregator commits to the tickets $`T_0,\ldots,T_{n-1}`$, word by word. The salt is a hash of that commitment, of $n$, of any fields that the scheme adds, of the pin described below, and of the counter. An oracle on the salt then gives the weight, all the dithers and the linear forms, independently of each other. The forms are common to all slots, and the $N$ dithers $\eta_i$ are common to all records.

**The record relation** says that Pack, run on the elements $cu_i+\eta_i$, meets no stop word and gives the claimed rounded $U$ and the claimed $f_i$. In the two flows, $f_i$ is computed from $T_i$ and $`\bar{P}_i`$, the hi in $`\bar{P}_i`$ must meet no stop word, and no word of $B_0$ may be $q-1$. For the clue, the relation also covers the claimed $P_i$ and the joining of colors. The verifier, *Ver*, checks the argument for this relation, checks that all public words are canonical, and runs a test of distinctness that each scheme specifies.

The schemes need slightly more than soundness. The tickets must be fixed before anyone sees the salt, so that none can be chosen to suit the forms or the dithers.

**Assumption (argument).** There is an efficient extractor that maps each salt query to one list of tickets, using only the oracle queries made before it, with the following property. For every adversary, with $Q_H$ queries in all, those of Ver included, except with probability $`\varepsilon_{\mathrm{arg}}`$, every record that passes Ver has a salt that was an oracle answer, and satisfies the relation for the list of that salt query.

The delivery theorems use an argument only through this property. Ours reduces the relation to one linear claim about the committed words, and opens that claim in the style of Ligerito, by [Novakovic and Angeris](https://eprint.iacr.org/2025/1187). Challenges lie in the 185.4-bit field $`E=\mathbb{F}_q[x]/(x^6-22)`$. We write $\mathrm{eq}$ for the multilinear equality polynomial, and $n$ is a power of two with $Nm\le n\le 2^{15}$ and $n\ge 256$, where $m=1$ in the two flows. Ver refuses any other $n$.

**Tables.** A *table* holds one ring element for each slot, so $nd$ words, cut into rows of $2^{19}$. There is a *ticket table* for each part of a ticket. There is a *digit table* for each radix of the split, which holds $x_t^j$ (or $\rho^j$) of a record at its place $j\ge 1$. Place $j=0$ is free. In the two flows it holds the three digits, of radices 1536, 1280 and 1024, of the 32 words $P_i+\zeta_i$ for each slot of the record, each less half its radix. The top digit is $`\bar{P}_i`$. One more table holds the low 13 bits of each word of $B_0$, as digits below 128 and below 64. The high part $h$ is public, with $U=8192h+4096$, and Ver checks that $`h<(q-1)/8192`$. For the clue, place 0 is unused and the elements $B_0$ are public, so Ver itself joins the colors, tests their stop words and computes $U$. In sign-then-finish, Ver also tests the stop word of $\alpha$.

1. **Commit.** Each row lists the coefficients of a polynomial, which is evaluated on the subgroup of order $2^{21}$. A Merkle leaf holds the values of all rows at one point. The ticket tables are committed first, and the other tables after the salt.
2. **Pin.** A commitment may be close to several codewords. To single one out, a point of $E^{19}$ is drawn after the first commitment, and the prover sends the multilinear value of every ticket row at that point. These answers are the *pin*, and they go into the salt.
3. **Challenges.** The transcript absorbs the second commitment, all public values, and a histogram for each digit table, whose counts must add up to the table's size. (The two kinds of low digit count as two tables here and in step 5.) One round then gives $\upsilon,\theta,\lambda,\gamma_0\in E$, $\xi\in E^{\log_2 n}$ and $\sigma\in E^{11}$.
4. **Products.** Write $`K'_t=\sum_aX^aK'_{t,a}`$ and $`z_t=\sum_aX^{-a}z_{t,a}`$, where the components are polynomials of degree below $C$ in $Y=X^N$. For slot $i$, the polynomial $`F_i=\sum_{t,a}K'_{t,a}z_{t,a}`$ is $P_i+(1+Y^C)H_i$, with $\deg H_i\le C-2$. The prover sends $H=\sum_i\mathrm{eq}(\xi,i)H_i$, receives $r\in E$, and in the two flows sends $v_P=\sum_i\mathrm{eq}(\xi,i)P_i(r)$, which for the clue Ver computes. A sumcheck over $(i,a)$ proves $\sum_i\mathrm{eq}(\xi,i)F_i(r)=v_P+(1+r^C)H(r)$. It runs on the multilinear extensions of the two arrays $`\mathrm{eq}(\xi,i)K'_{t,a}(r)`$ and $`z_{t,a}(r)`$, and so has degree 2. It ends in two claimed values for each $t$, one linear in the table of $`K'_t`$ and one in that of $x_t$. The color keys enter as further values of $t$, paired with the public $`\pm X^{-i}\mathsf{x}_l`$, whose values Ver computes.
5. **Ranges.** For each digit table, the product of $\upsilon-\text{word}$ must equal the product that its histogram gives over the table's range. The products are proved layer by layer down binary trees, as in [Thaler](https://eprint.iacr.org/2013/351)'s protocol. All trees share one sumcheck in each layer, combined by powers of a challenge, which is $\gamma_0$ at the top. Each tree ends in a claimed multilinear value of its table.
6. **Merge.** Every remaining claim is linear in the committed words: the pin; the values left by steps 4 and 5; the value $v_P$, through the digits of $P_i+\zeta_i$; the forms, as $`\sum_i\mathrm{eq}(\xi,i)\sum_m\theta^m\mathrm{form}_m`$; and the equations of Pack. For each record and each $`j<N`$, these say that $B_j+\langle w,x^{j+1}\rangle=A_j$ with $x^N=0$, where $B_j$ stands for $\tau^{-1}(\langle g,x^j\rangle+\rho^j)$ if $j\ge 1$, and $B_0$ for its high part and low digits. Coefficient $\mu$ of equation $j$ in record $\varrho$ is weighted by $\mathrm{eq}(\sigma,\mu)\lambda^j\mathrm{eq}(\xi',\varrho)$, where $\xi'$ is the part of $\xi$ that indexes records. The claims are merged by powers of a fresh challenge into one claim $\langle W,f\rangle=v$ on the vector $f$ of all committed words.
7. **Open.** The claim is opened in the four levels of the table below. At each level, sumcheck rounds bind the variables that index rows, and so fold the rows into one vector $g$ over $E$. The prover commits to $g$ as the 16 rows of the next level. A round with 20 grinding bits then gives positions and a challenge. The prover opens the current level's leaves at these positions. Folded in the same way, each leaf gives a claimed value of $g$ as a polynomial, and these claims are merged with the current one by powers of the challenge. At the last level $g$ has 128 entries and is sent whole. Ver checks its values at the positions directly, and seven more rounds reduce the claim to one value of $W$, which Ver computes.

The last step is fast because $W$ is a sum of a few dozen tensor products. The exceptions are the weights on $u_i$ and on the $x^j$ inside $z_i$, which pass through the transform of Pack. Each of these costs Ver one product in $R\otimes E$ and $N^2$ products in $E$.

A round's oracle query consists of the transcript's state, a digest of the messages since the last round, and a nonce. Its 32-byte answer is the next state and holds the grinding bits, and a second oracle expands it into the round's challenges, as in hypothesis H1 below. The salt is the state after the round that absorbs the scheme's fields. The trees are keyed by the state. The argument is malleable, and it is not zero-knowledge.

**Theorem (batch argument).** Model the hashes of rounds, messages, leaves and nodes, and the expansions, as random oracles with separate domains. Then the argument meets Assumption (argument) for every $n$ allowed above, with

```math
\varepsilon_{\mathrm{arg}}\le Q_H2^{-128.5}+3Q_H^2/2^{256}.
```

Each round has error at most $2^{-128.5}$, in the sense of step 3 of the proof.

| Level | Dimension $k$ | Length $n'$ | Agreement $A$ | List size $L$ | Queries | Error |
|-|-|-|-|-|-|-|
| 1 | $2^{19}$ | $2^{21}$ | 1,153,434 | 5 | 130 | $2^{-128.80}$ |
| 2 | $2^{15}$ | $2^{18}$ | 101,951 | 10 | 83 | $2^{-128.50}$ |
| 3 | $2^{11}$ | $2^{16}$ | 12,744 | 24 | 49 | $2^{-130.06}$ |
| 4 | $2^{7}$ | $2^{14}$ | 1,593 | 52 | 33 | $2^{-130.99}$ |

*Proof.* **1. Reading the oracle.** Call a run *clean* if no two queries in one domain have the same answer, and no answer equals a field, of the answer's own kind, in the input of an earlier query. The kinds are states, tree keys, tree digests and message digests, and an input has at most two fields of any one kind. So a run is clean except with probability $3\binom{Q_H}{2}2^{-256}$, counting Ver's queries. In a clean run, every state that Ver accepts leads back through queried inputs to one sequence of messages, each queried before the state that follows it. In particular the salt was an oracle answer. An expansion is first queried only after the round query that gives its input, so its challenges are uniform given all that came before.

When a root first appears in a message, read its tree downward through the queries made so far, and take 0 for a leaf that is missing or malformed. This gives an interleaved word. In a clean run no later query changes the reading, and a leaf that opens under the root equals the one read.

**2. Lists and the extractor.** At each level let $A$ be the least integer above $1.1\sqrt{kn'}$. The *list* of an interleaved word is the set of tuples of polynomials of degree below $k$ over $E$ that agree with it on a common set of at least $A$ positions. By Lemma 11 of [the page on the Johnson regime](../short-proofs/johnson-correlated-agreement.md), it has at most $L$ members, however many rows there are. At level 1 the words and the points lie in $`\mathbb{F}_q`$ and $A>k$, so interpolation puts the members' coefficients in $`\mathbb{F}_q`$.

At a salt query, the extractor follows the state back to the first root, the pin's point and the pin. It finds the list of the ticket word one row at a time. It decodes the next row by the algorithm of [Guruswami and Sudan](https://doi.org/10.1109/18.782097), extends the tuples found for the earlier rows, and keeps those that agree on $A$ common positions. There are never more than five. It outputs the member that fits the pin if there is exactly one, and zeros otherwise. Two members differ in some row, and so fit one pin with probability at most $19/|E|$ over the point. Hence, except with probability $10\cdot 19/|E|=2^{-177.9}$ in that round, at most one member fits any pin. Assume this, and let $T^{*}$ be the output.

**3. Doomed states.** Suppose that the public values do not satisfy the relation for $T^{*}$. From step 3 of the argument on, a transcript has a current interleaved word, at first that of both commitments together, and a set of *open claims* about a member $f$ of its list. Call the state *doomed* if every member breaks an open claim. We show that the state is doomed before the challenges of step 3, that whatever the prover sends, each round leaves it doomed except with probability $2^{-128.5}$, and that Ver refuses a doomed transcript at the end.

At the start, the open claims are the pin, the ranges and histograms, the equations of Pack, $`P_i=[\langle K',z_i\rangle]`$ (with the color terms, for the clue) for the $P_i$ that the digits or the public values give, and the forms. Let $f$ be a member that meets them all. Its ticket rows are in the list of the ticket word and fit the pin, so they are $T^{*}$. Now go down from $j=N-1$. The equation for $j$ says that $\langle g,x^j\rangle+\rho^j=\tau(B_j)$ for the true $B_j$. A split is a bijection from the words other than the stop word onto the product of the ranges, so no stop word occurs and the digits are the prescribed ones. The equation for $j=0$ then gives the true $B_0$. In the two flows it writes each word as $8192h$ plus a number below 8,192, which is at most $q-2$ as an integer, so $h$ is the true high part and the word is not $q-1$. The same argument gives the true $`\bar{P}_i`$, and then the forms give the true $f_i$. So the relation holds, against our supposition.

**4. Algebraic rounds.** Fix a member $f$, and a claim that it breaks. We bound the probability that it breaks no claim after the round, and then take a union over the five members. A broken pin stays open until the merge.

- *Step 3.* If a table has a word out of range, or another histogram, then the two products differ as polynomials in $\upsilon$, by unique factorization. Their degree is at most $nd\le 2^{26}$. If they differ at $\upsilon$, the combined claim on the roots is false except for at most five values of $\gamma_0$. A false equation of Pack, product or form gives a nonzero polynomial in $(\xi,\lambda,\sigma,\theta)$, of total degree below $2^{11}$. For the products, take a nonzero coefficient in $Y$ of $\sum_i\mathrm{eq}(\xi,i)P_i$ less its true value.
- *The point $r$.* Let $P=\sum_i\mathrm{eq}(\xi,i)P_i$ differ from the true sum, which is the remainder of $F=\sum_i\mathrm{eq}(\xi,i)F_i$ modulo $1+Y^C$. Then $F-P-(1+Y^C)H$ is nonzero for every $H$, of degree at most $2C-2$. Off its roots, either $v_P\ne P(r)$ or the claim of the sumcheck is false.
- *Sumcheck rounds.* If the current sum is false, the polynomial sent differs from the true one. Both have degree 2, so they agree at the challenge with probability at most $2/|E|$. In step 5 the factor $\mathrm{eq}$ of the round's variable is left out of the message. The claim is $(1-\varrho)t(0)+\varrho t(1)$ for that variable's coordinate $\varrho$, and Ver refuses if $\varrho=0$. At the end of a sumcheck, values that pass Ver's test against a false sum include a false one.
- *Layers.* If a left or right value is false, so is their interpolation at the next challenge, except for one value, and so is the combination over at most six trees, except for five values. At the leaves, a false value is a false linear claim.
- *Merge.* There are fewer than $2^{11}$ claims, so the merged claim is false except with probability $2^{11}/|E|$.

Each of these rounds errs with probability at most $5(2^{26}+2^{12})/|E|=2^{-157.1}$.

**5. Folds.** A round that binds a row variable takes the word with halves $(F_0,F_1)$ to $F_0+z(F_1-F_0)$, where absent rows count as zero. Parts 2 and 3 of the theorem on that page, at multiplicity 5, apply because $A\ge 1.1\sqrt{n'(k-1)}$. They show that at most $`\frac{8}{3}\,5.5^3\,(n')^2/(k-1)`$ values of $z$ are bad. For any other $z$, Lemma 1(b) there, applied to each row on the common set, makes every member of the new list the fold of a member of the old one. Each old member breaks the old sum, and so its fold breaks the new sum, except with probability $2/|E|$. The round's error is at most $2^{-153.6}$. That bound on bad challenges is due to [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (Theorem 5.12), and [Jo](https://eprint.iacr.org/2026/891) shows that interleaving costs nothing on a line.

**6. Queries.** We treat these as [Arnon, Chiesa, Fenzi and Yogev](https://eprint.iacr.org/2024/1586) do in WHIR. After a level's folds, the current word $F$ has one row, and every member of its list breaks the claim $\langle W,g\rangle=v$. The next commitment has a list of at most $L'$ members, the next level's $L$, and each member is a vector $g$ of length $k$. If $g$ is in the list of $F$, it breaks the claim. Otherwise it agrees with $F$ on fewer than $A$ positions, so $t$ independent uniform positions all fall there with probability at most $((A-1)/n')^t$. The values that Ver folds from opened leaves are those of $F$, which was fixed before the round. So $g$ breaks one of at most $t+1$ claims, and the merged one except with probability $t/|E|$. The grinding bits are independent of the challenges, so the round errs with probability at most $2^{-20}L'(((A-1)/n')^t+t/|E|)$. At the last level $L'=1$, a disagreement is refused at once, and otherwise the false claim passes through seven sumcheck rounds to Ver's final test, which it fails. [We compute](../../code/delivery/lattice-building-blocks/bounds.py) the table's entries and the errors above.

**7. The bound.** In a clean run, a record that passes Ver and breaks the relation has a chain of states, in which either the pin's round left two members that fit one pin, or some round left the doomed states. Both events are determined by the queries before that round's query, its answer and its expansion. So each query causes one with probability at most $2^{-128.5}$. ∎

The last step is the analysis of [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), in which each query gives the prover one try at a round. [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834) treat the same compilation against quantum attackers (Theorem 8.6). [Our implementation](../../code/delivery/lattice-building-blocks/prototype/) follows the seven steps for all three schemes.

#### Finish-then-sign in full

A wallet's address groups partition its diversifiers, and each group has a key $s$ and an entry $(b,K)$. An *output* is a tuple $(ad,dx,id,i,y,cm,hdr)$, in which $(id,i)$ points to a slot of a record. The label $ad$ fixes the note's other public inputs. The dithers $\zeta_i$ and $G(\mathrm{salt},i)$ are uniform in $R_C$.

**Ticket.** Put $dx=dv\oplus G(k,ad)$. The sender's randomness is $(r,\delta,e_1,e_2,e')=G(hs,k,ad,dv,sg)$, and we call this oracle call the *randomness query*. It gives the ticket $\mathrm{Tk}=(u,K')$.

**Record.** The weight has $[c]=1$, and $U$ is $B_0$ rounded. The aggregator commits to the values $`\bar{P}_i=\mathrm{hi}(P_i+\zeta_i)`$. The fingerprint $f_i$ consists of the values of 20 uniform linear forms over $`\mathbb{F}_q`$. The first two read only $T_i$, so that a sender can use them to find its slot, and Ver tests that this pair differs from slot to slot. The other 18 read both $T_i$ and $`\bar{P}_i`$. The identifier $id$ hashes the salt's input, all the $U$, all the $f_i$ and the argument. The *record test* runs Ver, rebuilds $id$ from Ver's input, and checks that $`i<n`$.

**Finish.** The host runs Pay and the record test, finding $i$ from the first two forms of Tk. It checks that the $\bar{P}$ that it received has entries below 1024 and agrees with $f_i$. Then it computes

```math
\omega=[c((b+a\delta)r+e_2)]-\mathrm{pad}(\delta)+\Delta k+G(\mathrm{salt},i),
```

stops if $\omega$ has a stop word, and puts $y=\mathrm{hi}(\omega)-\bar{P}\bmod 1024$. The note key is $G(k,ad,H(id,i,y),dv,pk)$, and the device's signature covers $(id,i,y)$. The cell is valid only if its record is mined. A filler sends a uniform ticket, draws $\omega$ by a PRF of the salt, and runs the same steps.

**Check** takes an address, its entry and a seed $k$, and uses no secret key. It reads the record from the chain, and accepts if all of the following hold.

1. The record test passes.
2. $`k\in\mathbb{Z}_{128}^{32}`$, and $y$ has entries below 1024.
3. $dx$ unmasks to the address's $dv$.
4. $\omega$ has no stop word, and the 20 forms on $`(\mathrm{Tk},\ \mathrm{hi}(\omega)-y\bmod 1024)`$ equal $f_i$.
5. Open accepts under the note key.

A disclosure is verified by Check and Disc, as in Rule D5.

**Dec** is the reader. Under each group's key, it rounds

```math
\big(yG'+\zeta_i-\mathrm{pad}(s)-G(\mathrm{salt},i)\big)/\Delta
```

to the nearest integers modulo 128, which gives a seed $k'$, and uses that to unmask $dv$. It selects, without a branch, the group under which $dv$ lies in that group and Open accepts. Then it accepts if Check accepts $k'$ at its own address for $dv$.

#### The noise

Decoding tolerates an error of $\Delta/2=4G'$. The two roundings by hi can use up $G'$ of that, which leaves about $5.9\cdot 10^6$ for $\nu_i$, whose deviation is typically $2.6\cdot 10^5$. For the clue, whose test Near is defined below, the figures are $3.5\cdot 10^6$ and about $2.2\cdot 10^5$. We need this much room because an attacker may know the payee's key, and may search through both seeds and salts for a misreading.

**Assumption (noise).** Let $n\le 2^{15}$ and $n_W\le 2^{30}$. Suppose that before a salt is drawn, all tickets are fixed, and each sender's randomness has been chosen from among $Q_H$ oracle answers.

Call a slot *misread* if it holds $T_i=\mathrm{Tk}$ for an honest key, and the finish computed from its randomness and the true record has no stop word but is read wrongly. In finish-then-sign this means that $k'\ne k$. For the clue it means that Near fails, although $i\not\equiv 0\pmod N$ and the ticket has the color of its record.

Exclude an event on the keys and the randomness, of probability $`\varepsilon_{\mathrm{key}}=n_W2^{-150}+Q_H2^{-280}`$. Then the probability that a fresh salt meets no stop word and has a misread slot is at most $\delta_F=n_W2^{-250}$ for finish-then-sign, and at most $\delta_Q=2^{-128}$ for the clue.

*Proof sketch.* The reader sees $\nu_i$ plus two roundings by hi and a wrap of at most 1, or plus one rounding for the clue. Thanks to $\zeta_i$ and the dither in $\omega$, each rounding is uniform on $G'$ values and independent of $\nu_i$, so we can average over it.

Fix the keys and the randomness. The digits are then independent and uniform for every $c$, and so independent of $c$, by Lemma (packing) and by Lemma (colors) below. Each occurs once in a coefficient of $\nu_i$. So the digits of radix $\beta_t$ together add a sub-Gaussian term with variance proxy

```math
(N-1)\,\beta_t^2\,\Vert e_{K,t}+e'_t\Vert^2/12.
```

The remainders and the digits of the colors act alike. So does $\theta$, whose proxy is $8192^2/12$ times the squared norm of the shifted secret that multiplies it. The drawn coefficients of the weight add $\Vert s'e_1-er-e_2\Vert^2/2$. Where $[c]=1$, the fixed coefficient adds at most $3d+1$, which we take off the margin.

A digit has mean $-1/2$, but the means mostly cancel, since $`\sum_{j\ge 1}X^{-ik_{j-1}}=-X^{-ik_{N-1}}`$ for $i\not\equiv 0$. In slot 0 the sum is larger by $N$. The clue leaves that slot unused, and for finish-then-sign we carry the larger mean in the tail bound.

Finally, the attacker may choose the randomness for which the resulting tail bound $Y$ is largest. We pay for that by Markov's inequality on a higher moment. Over the key and its at most $Q_H$ randomness queries, for any threshold $\mu$ and any exponent $\alpha\ge 1$,

```math
\Pr[\max_jY_j>\mu]\le Q_H\,\mathbb{E}[Y^{\alpha}]/\mu^{\alpha}.
```

We choose $\mu$ so that this is $2^{-152}$ for each key at $Q_H=2^{128}$, once for slot 0 and once for the other slots. Another $2^{-151}$ for each key pays for a large spectral norm, and $2^{-280}$ for each randomness query pays for a large $\Vert s'e_1-er-e_2\Vert$. These make up $`\varepsilon_{\mathrm{key}}`$. Outside them, a union over the coefficients of $2^{15}$ slots bounds a misreading. [A script](../../code/delivery/lattice-building-blocks/bounds.py) searches for the best $\alpha$, and finds at most $2^{-263}$ for finish-then-sign and $2^{-132}$ for the clue, within the stated $\delta_F$ and $\delta_Q$. ∎

#### Delivery and privacy for finish-then-sign

The first theorem says that the late check does its job. An output that passes Check has the true ticket and the true product, so its finish is the one that an honest sender would have made from that seed, and the payee decodes it. A finish that has been pushed to the edge of decoding is refused whichever way it falls.

**Theorem (finish-then-sign: delivery and disclosure).** Make Assumptions (argument) and (noise), and give the adversary all keys. Exclude collisions of digests, of $pk$ and of $cm$, and digests that are used before the oracle has returned them. Then, except with probability

```math
\varepsilon_1=\varepsilon_{\mathrm{arg}}+Q_Hn2^{-236}+Q_H^2n2^{-296}+Q_H\delta_F+\varepsilon_{\mathrm{key}},
```

the following hold at an honest address with its true entry.

(a) If Check accepts $k$, then its randomness query preceded the salt query, $\mathrm{Tk}=T_i$, $y$ is the finish on the true $`\bar{P}_i`$, and Dec accepts with $k'=k$.

(b) Dec accepts only if Check does.

(c) An honest finish on a mined record passes Check.

(d) An accepted disclosure under an honest payee's $fp$ runs Check at that address and its true entry.

With the bound of Theorem (batch argument), $n=2^{15}$ and $n_W=2^{30}$, [we compute](../../code/delivery/lattice-building-blocks/bounds.py) that $\varepsilon_1$ reaches 1 at $Q_H=2^{126.9}$. The two terms of $`\varepsilon_{\mathrm{arg}}`$ make up almost all of it.

*Proof.* (a) Extract the tickets at each salt query, so that $U$ and $f_i$ are true. The true $`\bar{P}_i`$ does not depend on the forms. The attacker picks $y$ after seeing the forms, so it can make $\mathrm{hi}(\omega)-y$ any of the $2^{320}$ vectors $\bar{P}''$ in range. Suppose that the 20 forms on $(\mathrm{Tk},\bar{P}'')$ equal $f_i$. There are three bad cases.

1. $\mathrm{Tk}=T_i$ but $`\bar{P}''\ne\bar{P}_i`$. Then 18 uniform forms vanish on a nonzero vector, which has probability at most $`2^{320}q^{-18}<2^{-236}`$ for each salt and slot.
2. The randomness query preceded the salt query, and $\mathrm{Tk}\ne T_i$. Then all 20 forms are uniform on the difference, which gives $`2^{320}q^{-20}<2^{-298}`$ for each randomness query, salt and slot.
3. The randomness query came later. Then the $3d$ coefficients of $(e_1,e')$ are fresh, and they enter Tk additively.

In the third case, let $\gamma_j$ be the columns of the forms on those coefficients. The likeliest value of the 20 forms has probability

```math
q^{-20}\sum_{\lambda\in\mathbb{F}_q^{20}}\prod_j\cos^2(\pi\langle\lambda,\gamma_j\rangle/q).
```

Over the choice of forms, each term with $\lambda\ne 0$ has mean $2^{-6144}$. By Markov's inequality, the whole is at most $2q^{-20}$, except with probability $2^{-5500}$ per salt. So this case costs $2^{321}q^{-20}+2^{-5500}$, and the last two cases together cost less than $2^{-296}$.

Outside these cases $`\mathrm{hi}(\omega)-y=\bar{P}_i`$, so by Lemma (residual) and Assumption (noise), the address's group decodes $k$. Then $dx$ gives $dv$, and Open accepts. Dec could select another group only with another $dv$. Off collisions of $pk$, that would put a second $pk$ under the same note commitment.

(b) This is the definition of Dec. (c) In an honest finish, $\mathrm{hi}(\omega)-y$ is the $\bar{P}$ that passed the forms, and the signed $id$ fixes the record. (d) The shown $fp$ and Pay fix the address and the entry. ∎

For privacy we ask that an output hide both its payee and its contents, even if the host is led to finish the same ticket $\kappa$ times.

**Game (privacy, $\kappa$ finishes).** The adversary holds two honest addresses of distinct wallets, with their entries, and runs all aggregators and all other senders. The challenger holds a hidden bit. In each of $n_C$ challenges, the adversary names a fresh label and two pairs of an address and a plaintext. The challenger returns $dx$ and the ticket for the pair that the bit selects. It then returns an output, with the cell's memo encrypted under the note key, on each of up to $\kappa$ records of the adversary's choice. The adversary may call Dec of both wallets on any record and output, except the outputs that the challenger made. Its advantage is its probability of guessing the bit, less one half.

**Theorem (finish-then-sign: privacy).** Under Assumptions (argument) and (noise), the advantage for $\kappa=11$ is at most

```math
\varepsilon_1+\varepsilon_W+\mathrm{PRF}+2\,\mathrm{KD}_{\mathrm{r}}+n_C(2\,\mathrm{RL}_2+\mathrm{KD}_{\mathrm{u}})+n_CQ_H2^{-224}+\varepsilon_{\mathrm{note}}.
```

Here $`\varepsilon_{\mathrm{note}}`$ covers three things: the events excluded in the previous theorem; the hiding of notes under uniform note keys; and Open accepting, under an unqueried note key or a challenge's note key, an output that the challenger did not make.

If both pairs of every challenge name the same address, the bound holds for any $\kappa$, and without $\varepsilon_W$ and $`\mathrm{KD}_{\mathrm{u}}`$.

So the limit of 11 finishes is needed only to hide the payee. The contents stay hidden over any number. The host has to count its finishes of a ticket, over all aggregators and including those at which it stops. A host that is copied or rolled back can lose that count, and past 11 finishes the theorem does not cover its payee.

*Proof.* Let *Ask* be the event that the adversary makes an oracle query at a challenge seed $`k^{*}`$. We bound the probability of a right guess or Ask, through a sequence of games. Every reduction below picks the seeds itself, so it can test this event, and each step is paid for once.

1. Make the values that a PRF derives uniform.
2. Answer a call of Dec without the secret keys: run the record test, and search the randomness queries of the adversary and the challenger for one that Check accepts. This changes nothing until the first call that Dec would answer otherwise. To bound that event, run Dec on every call once the game has ended. Then no reader's query precedes a salt query, so by parts (a) and (b) of the previous theorem, Dec accepts exactly when the search succeeds. Later steps use only the search. Before Ask, a query at $`k^{*}`$ is the challenger's, and names $`ad^{*}`$ and $`dv^{*}`$. Its note key is unqueried unless $(id,i,y)$ was finished, so we refuse there, at a cost inside $`\varepsilon_{\mathrm{note}}`$. We also refuse a finish that repeats a salt of its challenge with another $(U,i,\bar{P})$. Outside the previous theorem's failure events, which $\varepsilon_1$ counts, no such finish passes the host's tests. One that passes them also passes Check on its record, so by part (a) it has the true $U$ and $`\bar{P}_i`$, with $\mathrm{Tk}=T_i$, and the test of distinctness leaves one such $i$.
3. The secret keys now occur only in the entries. Make the $b$ of each of the two addresses uniform, beside a real $K$.
4. Draw afresh the mask of $dv$, the sender's randomness and the note keys at $`k^{*}`$. This shows only on Ask.
5. Take each challenge in turn, and guess which of the two addresses it pays. Draw its shift $`\delta^{*}`$ first, and put $`b=b'-a\delta^{*}`$. Then $u$ and $t=b'r+e_2$ are two Ring-LWE samples, and we make them uniform. A salt now gives one $\omega$ per challenge, namely $[ct]$ plus terms free of $t$. By Lemma (weights), used once at $Q=Q_H$, the values $\omega$ at up to 11 salts are independent and uniform, including those at which the sender stops.
6. Each $`\delta^{*}`$ now occurs only in its $K'$, so we make that uniform.

At this point only notes under fresh keys depend on the bit. The 224-bit seeds are unused, so Ask has probability at most $n_CQ_H2^{-224}$.

For the last claim, stop once $t$ is uniform. Since $c_0=1$, every $\omega$ reads $`k^{*}`$ only through $`t_0+\Delta k^{*}`$, which is uniform. ∎

The game has two addresses. If the adversary holds the addresses and entries of all $n_W$ group keys, and names any two addresses in each challenge, the same proof gives $`n_W\mathrm{KD}_{\mathrm{r}}`$ and $`n_W\mathrm{RL}_2`$ in place of $`2\,\mathrm{KD}_{\mathrm{r}}`$ and $`2\,\mathrm{RL}_2`$, since step 3 goes key by key and step 5 guesses one of $n_W$ keys. At $2^{30}$ keys and $2^{32}$ challenges, which is 16 months at 100 payments per second, $`\mathrm{RL}_2`$ is then multiplied by $2^{62}$.

#### Colors

Most of a 7-byte clue is its share of $U$, so it pays to let several records share one element. The step is another key switch. Split two elements $V^0,V^1$ into one vector of digits $\mathsf{x}$, and replace them by the single element $\langle D,\mathsf{x}\rangle$, for a public uniform $D$. For each side, the payee publishes a *color key*, which encrypts its secret under a fresh one. This turns a product of the old secret with that side's element into a product of the fresh secret with the new element, plus a term that can be folded into $P_i$.

**The tree.** With $`m\in\{2,4\}`$ colors, $m$ consecutive records are the leaves of a binary tree. A record's color is its position, which in bits is $\iota_1$ or $\iota_1+2\iota_2$. Level $l$ has a public uniform $D_l\in R^4$. It joins two nodes $V^0,V^1$, which at level 1 are the elements $B_0$ of two records, by splitting

```math
V^{\iota}+\xi_l^{\iota}=\langle\Gamma_{\iota},\mathsf{x}\rangle+\mathsf{r}^{\iota}.
```

Here $\mathsf{x}\in R^4$ holds the two pairs of digits, and $`\Gamma_{\iota}`$ has the two-digit gadget in half $\iota$ and zeros in the other. The parent is $\langle D_l,\mathsf{x}\rangle$.

**The dithers.** The salt gives the $\eta_i$, which are common to all records, and uniform $\xi_1^1,\xi_2^0,\xi_2^1$. We take $\xi_1^0=0$. It also gives integers uniform in $[0,8192)$, which are added without reduction to the root's coefficients in $[0,q)$ before they are rounded. The result, less this last dither, is $U$, and $\theta$ is the root less $U$.

**The keys.** With fresh short secrets and errors, an address adds the color keys

```math
W^{\iota_1}=D_1t^{\iota_1}+\Gamma_{\iota_1}s+e^{\iota_1},\qquad W^{\iota_1\iota_2}=D_2t^{\iota_1\iota_2}+\Gamma_{\iota_2}t^{\iota_1}+e^{\iota_1\iota_2},
```

the second kind only for $m=4$. A ticket adds the keys for its own color, under fresh short shifts:

```math
W'_1=W^{\iota_1}+D_1\delta_1+\Gamma_{\iota_1}\delta+\hat{e}_1,\qquad W'_2=W^{\iota_1\iota_2}+D_2\delta_2+\Gamma_{\iota_2}\delta_1+\hat{e}_2.
```

For a record of that color, write $s_1=t^{\iota_1}$, $s_2=t^{\iota_1\iota_2}$ and $`s'_l=s_l+\delta_l`$, and let $`\tilde{e}_l`$ be the total error of $`W'_l`$. At the node on level $l$ above the record, let $`\mathsf{x}_l`$ be the digits and $`\mathsf{r}_l`$ the remainder on the record's own side.

**Lemma (colors).** (a) If $`W=D_lt+\Gamma_{\iota}\sigma+\tilde{e}`$, then we have the *level identity*

```math
\sigma V^{\iota}=\langle W,\mathsf{x}\rangle-t\langle D_l,\mathsf{x}\rangle-\sigma\xi_l^{\iota}+\sigma\mathsf{r}^{\iota}-\langle\tilde{e},\mathsf{x}\rangle.
```

So for $m=4$, Lemma (residual) holds with

```math
P_i=[\langle K',z_i\rangle]+[X^{-i}(\langle W'_1,\mathsf{x}_1\rangle-\langle W'_2,\mathsf{x}_2\rangle)],
```

```math
\mathrm{pad}(s,s_1,s_2)=[X^{-i}(s_2U+s_1\xi_2^{\iota_2}-s\xi_1^{\iota_1})-s\eta_i],
```

with the same pad at $(\delta,\delta_1,\delta_2)$, and with the term $s'\theta$ in $\nu_i$ replaced by

```math
s'\mathsf{r}_1-\langle\tilde{e}_1,\mathsf{x}_1\rangle-s'_1\mathsf{r}_2+\langle\tilde{e}_2,\mathsf{x}_2\rangle+s'_2\theta.
```

For $m=2$, drop $`W'_2`$, put $-s_1U$ for the first two terms of pad, and put $`-s'_1\theta`$ for the last three terms of the replacement.

(b) Fix all the tickets and $c$, and extend the splits to their stop words as before. For any one record, the following are independent and uniform: its elements $`B_1,\ldots,B_{N-1}`$, the two split elements at each level above it, and the coefficients of $\theta$, on $[-4096,4096)$.

(c) Given $s$, the gap between an address's color keys and uniform values is at most $`2\,\mathrm{RL}_4`$ for $m=2$, and $`6\,\mathrm{RL}_4`$ for $m=4$.

*Proof.* (a) Expand $\langle W,\mathsf{x}\rangle$, using $`\langle\Gamma_{\iota},\mathsf{x}\rangle=V^{\iota}+\xi_l^{\iota}-\mathsf{r}^{\iota}`$. A shifted color key has the same shape for the shifted secrets. So we can apply the identity to $s'B_0$, and then to the parent on level 1.

(b) The transformed dithers $`\hat{A}_j=N^{-1}\sum_iX^{ik_j}\eta_i`$ are independent and uniform, and every record's $A_j$ is a constant plus $`\hat{A}_j`$. The map from $`(\hat{A}_j)_{j\ge 1}`$ to our record's $`(B_j)_{j\ge 1}`$ is a triangular bijection. Given these, every record's $B_0$ is a constant plus $`\hat{A}_0`$, so $`(\hat{A}_0,\xi_1^1)`$ maps bijectively to the pair that is split on level 1. Given that too, both parents on level 1 are fixed, and $\xi_2^0,\xi_2^1$ make the next pair uniform. The last dither does the same for $\theta$. A stop word in another record only discards the salt, so it does not raise the probability that a salt is both kept and bad.

(c) A secret on the top level occurs only in its own color key, which is four Ring-LWE samples plus a known term. Replace these keys one at a time, and then the same holds one level down. ∎

#### The clue in full

The secret $s$ is derived from the viewing key by a PRF, and serves only for clues. The entry consists of $(b,K)$ and the color keys. It is hashed as a tree, as in Rule D4, with the root in the address's body, and we put $ah=H(\text{root},pk)$.

Here $b$ is rounded so that it can be sent in 28 bits per coefficient. Working coefficientwise over the integers, with $as+e$ in $[0,q)$, it is

```math
b=8\lfloor(as+e+o)/8\rfloor-o+4.
```

The public dither $o$ has coefficients in $[0,8)$, and is hashed from a fresh uniform 256-bit string in the entry. We count the rounding error as part of $e$, and redraw a key if any quotient takes its least or largest value.

From now on $k$ is the cell's 256-bit note key. The number of colors is $`m\in\{1,2,4\}`$, and $Nm$ divides $n$. For $m=1$, $U$ is $B_0$ rounded.

**Ticket.** The sender draws a uniform color, which is public. The randomness query $G(ah,ad,k,\text{color},m)$ gives the sender's randomness and a digest $h$. The sender uploads $h$ and $\mathrm{Tk}=(u,K',W')$.

**Record.** Slot 0 of each record holds a filler that is never finished. The salt also hashes $m$, all the $h_i$, and a context that the ledger rules will supply. It gives a free weight, dithers $\zeta_i\in R_C$, and one uniform linear form $\gamma$ with values in $E$. The products $P_i$ and the fingerprints $f_i=\gamma(T_i)$ are public, and so are all the $B_0$. Ver tests that the $f_i$ are distinct.

As in Rule D1, $id_0=H(\mathrm{salt},m,\text{root})$ for the root of the tree of elements $U$, and $id$ is a hash over $id_0$. Whoever runs Ver rebuilds $id$ from the record, and gives each slot the 128-bit check value $\chi_i=H(id,i,h_i,f_i,P_i)$. The aggregator's reply is the salt, $U$ and its path, $i$, $P_i$ and the other inputs of $id$.

**Finish.** The sender computes its tag $y$ as

```math
\omega=[c((b+a\delta)r+e_2)]-\mathrm{pad}(\delta,\delta_1,\delta_2),\qquad y=\mathrm{hi}(\omega-P_i+\zeta_i).
```

It takes $id$ and $\chi_i$ from a record that has passed Ver, and releases the tag only if all of the following hold.

1. Pay passes on the parts of the entry for its color.
2. $id$ is rebuilt from the reply's salt, the ticket's $m$ and the leaf $(\lfloor i/(Nm)\rfloor,U)$.
3. $\chi_i=H(id,i,h,\gamma(\mathrm{Tk}),P_i)$.
4. Its color is $\lfloor i/N\rfloor\bmod m$, and $i\not\equiv 0\pmod N$.
5. No stop word occurs.

A filler draws a uniform color, sends a uniform $(h,T)$, draws $\omega$ by a PRF of the salt, and runs the same tests on the reply.

**Near** is the wallet's test for a hit, and uses its secret keys. It passes if both coefficients of

```math
yG'+G'/2-\zeta_i-\mathrm{pad}(s,s_1,s_2)
```

are within $\vartheta=4.5\cdot 10^6$ of zero modulo $q$.

**Check** takes $ah$, the entry, $ad$ and $k$, and uses no secret key. It reads $m$, the salt, $U$, $P_i$ and $\chi_i$ from the verified record, and the color from $i$. It accepts if $i\not\equiv 0\pmod N$, if $\chi_i$ recomputes from $(h,\mathrm{Tk})$, if no stop word occurs, and if $y$ recomputes.

**Theorem (clue primitive).** Let all records pass Ver and all entries be true. For (a) and (c), make Assumptions (argument) and (noise), and put

```math
\varepsilon_0=\varepsilon_{\mathrm{arg}}+Q_H2^{-128}+3Q_H^2n2^{-256}+Q_Hn2^{-185}+Q_H\delta_Q+\varepsilon_{\mathrm{key}}.
```

(a) *True tags hit.* Give the adversary all keys. Except with probability $\varepsilon_0$, Check at an honest address implies Near, and a released honest tag passes Check.

(b) *False hits are rare.* For any tickets and keys, a uniform tag passes Near with probability at most $\phi=(5/1024)^2\approx 2^{-15.36}$.

(c) *Clues look like fillers.* Let the adversary hold all addresses and entries, and see no result of Near. Each challenge names an honest address, a label and $m$. The challenger draws a uniform $`k^{*}`$ that is otherwise unused, sends one $`(h^{*},T^{*})`$, and finishes it on the adversary's replies. Among the replies that pass every test other than the stop, there may be at most 14 salts. Then the gap between real challenges and fillers is at most

```math
2\varepsilon_0+\varepsilon_W+\mathrm{PRF}+n_CQ_H2^{-256}+2.1\,n_W(\mathrm{KD}_{\mathrm{r}}+6\,\mathrm{RL}_4)+2.1\,n_C(n_W\mathrm{RL}_2+2\,\mathrm{RL}_4+\mathrm{KD}_{\mathrm{u}}).
```

The term $3Q_H^2n2^{-256}$ brings $\varepsilon_0$ to 1 at $Q_H=2^{121.2}$ for 4,096 slots and at $2^{119.7}$ for $2^{15}$, and the bound of (c) half a bit sooner.

*Proof.* (a) Exclude collisions, and digests that are used before the oracle has returned them. Then $id$ fixes the salt, $m$ and the root, the salt fixes all the $h_i$, and the argument fixes $f_i$, $P_i$ and $U$. So a query for a check value at $(id,i)$ has one target, which another input meets with probability $2^{-128}$. Hence, if Check accepts, $h=h_i$ and $\gamma(\mathrm{Tk})=f_i$.

A randomness query that comes after the salt query meets one of the $Q_Hn$ listed digests with probability $Q_Hn2^{-256}$. So we may take it that the query came first, and is the only one with that $h$. Then both Tk and $T_i$ precede $\gamma$, which vanishes on a nonzero difference with probability $1/|E|$. So $\mathrm{Tk}=T_i$. This ticket has the color of its record, since Check reads the color from $i$. So Near follows from Lemmas (residual) and (colors) and Assumption (noise).

A released tag passes Check by the proof of Rule D1. The path makes the reply's $U$ the record's, $\chi_i$ fixes $P_i$, Pay fixes the parts of the entry by level and color, and the tag reads nothing else.

(b) The 1,024 points $yG'+G'/2$ are at cyclic distance at least $G'$ from each other, and $`2\vartheta<5G'`$. So at most five values of each coordinate pass.

(c) In both worlds, first refuse a reply that repeats a salt of its challenge with another $(i,U,P_i)$. Since the $f_i$ are distinct, the steps of (a) bound the cost of this. The secret keys occur only in the entries, so we can make the color keys uniform by Lemma (colors), and then each $b$ uniform beside a real $K$.

Draw the sender's randomness and $h$ at $`k^{*}`$ afresh. As in step 5 of the proof of Theorem (finish-then-sign: privacy), make every $(u,t)$ uniform, and then the values $\omega$, by Lemma (weights). The shifts now occur only in the ticket, so we replace $`W'_2`$, then $`W'_1`$, and then $K'$. The tests for release are public functions of the ticket and the reply, except for the stop, which reads the uniform $\omega$. Finally, restore the entries.

It remains to account for the rounding of $b$. If $as+e$ is uniform and is not redrawn, then the quotient and the dither are independent and uniform. So each coefficient of $b$ is uniform on all but 9 values and determines its dither, which the reduction to $`\mathrm{KD}_{\mathrm{r}}`$ programs. On an extreme quotient, that reduction goes on with a real key of its own. The reduction to $`\mathrm{RL}_2`$ outputs 0 when $`b'-a\delta^{*}`$ has an excluded value. Each loses a factor of $`(1-9/q)^{-d}<1.01`$. An earlier query at the dither's string costs $n_WQ_H2^{-256}$ each way. We count that inside the term $3Q_H^2n2^{-256}$, since (c) does not use the part of it that pays for late randomness queries. ∎

#### The clue on the ledger

Anyone who has an address can make tags that hit it, and we want each such hit to cost a payment to that address. So the cell shows its tag under a mask that depends on the key that the note pays, and a wallet unmasks with its own key. If the note pays someone else, the wallet sees the tag plus the difference of two masks. A sender who knew that difference could cancel it. We therefore make the sender commit to its tag first, and draw the masks from a block hash that comes later. This also keeps one clue from hitting many wallets, beyond the false rate. [Liu and Tromer](https://eprint.iacr.org/2021/1256) define resistance to that denial of service (their Section 8), and [Liu, Sotiraki, Tromer and Wang](https://eprint.iacr.org/2024/510) obtain it from LWE, with no help from the ledger.

**Classes.** There is one public minimum value $V_1>0$. A cell in class 1 must pay at least $V_1$. Class 0 is for fillers, a wallet's own cells and dust, and wallets never test for it. A wallet has a public number $n_a$ of clue addresses, each with a static $pk$.

**Sending.** The three messages are the ticket, then a commitment $cT$ to $(pk,\text{class},y,nf)$, where $nf$ is a nullifier of the sender's cell, and then the cell. Let $bh$ be the hash of the record's block. The cell shows

```math
\hat{y}=y\oplus Y\varkappa,
```

where $\varkappa$ is a 128-bit keyed hash of $(pk;id,i,\text{class})$, and $Y$ is a binary $20\times 128$ Toeplitz matrix drawn from $H(id,bh,i)$. The cell's proof opens $cT_i$ to the $pk$ and class of the paying output and to the cell's $nf$. It also enforces the class's minimum value, and computes $\hat{y}$.

**Carrier.** The record rides in its publisher's transaction. That transaction's nullifier is the context in the salt, and its signature covers $id=H(id_0,\text{root of all }cT)$. Carriers use a variant of the cell's proof with no clue.

**Expiry.** A cell with the signed height $ht$ may use a record of height $ht'$ if $`ht'\le ht<ht'+16`$, and is mined in a later block than the record. Cells expire after 64 blocks in [the sealed-cell design](../systems/sealed-cell-design.md), so a slot lives for 80.

**Release.** The randomness of $cT$ is a PRF of the whole reply, under the key $G(k,\text{color},m)$. The sender answers every reply with a commitment, using a fixed $y$ on a stop. It releases the cell once for a given $id_0$, and only on two conditions. The tests of Finish must pass on the $id$, $\chi_i$ and $bh$ that the block header binds, and the chain's $cT_i$ must be the one that it sent for that reply. The sender counts the salts on which the tests other than the stop have passed. After the fourteenth it sends no further commitment and releases no further cell for this ticket, and starts again with a new note key. Fillers keep the same count.

**Block headers** bind $U$, $\chi$, $P$, the commitments, and a column of the $\hat{y}$ sorted by slot. Validators run Ver, and rebuild $id_0$, $id$ and $\chi$.

**Reading.** A hit is now a pass of Near on $\hat{y}\oplus Y\varkappa$, at the wallet's own $pk$ and class 1. The wallet reads fixed windows of blocks, once they are 128 blocks deep and the servers have signed the tip. It fetches the cells that hit, as rows of a three-server PIR whose view depends only on the number of rows, up to an error $`\varepsilon_{\mathrm{pir}}`$.

A row is *acknowledged* (Ack) if In accepts it at this $pk$, its value is at least $V_1$, and Check accepts the unmasked tag. Other rows are dropped unseen.

**Padding.** The number of hits depends on $s$, so we want the number of fetches to depend only on the Acks. Let $n_w$ count all the slots alive in the window. To bound the false hits, fix a public $\sigma_w>0$ for each length of window, and let

```math
\mathrm{tail}(n)=\lfloor(40\ln 2+\sigma_wnn_a\phi)/\ln(1+\sigma_w)\rfloor.
```

Put $M=M'=60$, and allow $J=\mathrm{tail}(n_w)+M'$ rows for hits that are not acknowledged.

The wallet fetches in stages $j=0,\ldots,6$, and stage $j$ brings the padded total to $2^jM+J$ rows. It goes on if hits remain, or if more than $2^jM$ rows have been acknowledged. Going on from stage 6 means reading the window whole. To hide its timing, the wallet does the work of rebuilding for every row, sends at fixed times, and releases results after one public delay that covers stages 0 to 6.

**Full readers,** who scan every ciphertext, never use $s$. As a wallet rule, they credit a note in full if Check holds, if its value is below $V_1$, if it has no slot, or if $cT$ opens to class 0. Otherwise they credit its value less $V_1$. A disclosure proves the credited amount.

**Theorem (clue on the ledger).** Assume that records are valid, that $bh$ is unpredictable until its header exists, and that at most one server is bad. Assume that each sender keeps its count, or else that its ticket is in at most 14 mined records, dropped blocks included. Let the commitment be ideal, meaning that its content is fixed and extractable before it is hashed into $id$. For a window, let $n_x$ count the slots under dropped headers that have valid proof of work, exist when the window is read, and have a height at which their slots would be alive in the window.

(a) Ack is a function of the address, the chain and the wallet's KEM key, and does not read $s$. It implies a hit, up to $\varepsilon_0$ and the error of In.

(b) Call a hit *unpaid* if its cell does not pay at least $V_1$ to the tested $pk$ in class 1. Up to the knowledge error of the cell's proof, and the probability that $\varkappa$ at a tested key equals $\varkappa$ at a different key or class that $cT_i$ holds, there are at most $\mathrm{tail}(n_w+n_x)$ unpaid hits, except with probability $2^{-40}$ per wallet and window. For an ideal hash, outside the events that $\varepsilon_0$ pays for, values of $\varkappa$ agree in this way with probability at most $Q_H2^{-128}$, for all keys and windows together.

(c) In each window that is read, count the cells that do pay in this way but have no Ack, and add $\mathrm{tail}(n_w+n_x)-\mathrm{tail}(n_w)$. Suppose that the total is always at most $M'$. Then the adversary's view can be simulated from fillers, from the sets of Acks as the wallet acts on them, and, at the servers, from the last stage reached. That stage depends only on the number of Acks. Its eighth possible value, a whole read, also shows to holders of the address by its delay. The error of the simulation is the sum of those in (a) and (b) (with the $2^{-40}$ counted once for each pair of a wallet and a window), $`\varepsilon_{\mathrm{pir}}`$, the zero-knowledge error of the cell's proof, the hiding error, twice the privacy term of the cell's KEM, and the gap in part (c) of Theorem (clue primitive).

(d) Suppose that the condition in (c) fails for at most $x$ pairs of a window and a reader in every run. Then there is a simulator with the same inputs, which also reads the adversary's oracle queries and the contents of its commitments, with the following property. Add the errors of (c), other than those of (a) and (b), to the simulated probability of any event. Its real probability is at most $8^x$ times that sum, plus the errors of (a) and (b).

Over ten years of daily syncs, the $2^{-40}$ of (b) adds up to $2^{-28}$ for one wallet and to $2^{-8}$ for $2^{20}$ wallets. For $2^{30}$ wallets it reaches 1 after 1,024 windows. The sum in (d) is at least $2\varepsilon_0\ge 4Q_H2^{-128}$, so that bound is vacuous once $8^xQ_H\ge 2^{126}$, which at $Q_H=2^{64}$ is $x=21$.

*Proof sketch.* (a) Block headers bind the inputs of Check, so part (a) of Theorem (clue primitive) applies.

(b) The commitment's content $(pk',\text{class}',y,nf)$ and the pad are both fixed before $bh$. The content is fixed even before $id$. So each query for $\varkappa$ at a tested key under $(id,i)$, the wallet's own included, is compared with one value $\varkappa'$, the one at $(pk',\text{class}')$. If the inputs differ, the two agree with probability $2^{-128}$. Each pair of a header and a slot has its own $Y$, and serves only one cell, because $nf$ can be published only once. By expiry, at most $n_w+n_x$ such pairs could ever have served a cell of the window. For an unpaid hit, the reader tests $y\oplus Y(\varkappa\oplus\varkappa')$ with $\varkappa'\ne\varkappa$, and a uniform Toeplitz matrix maps a nonzero vector to a uniform one. So, given the past, each pair hits one of the $n_a$ keys with probability at most $n_a\phi$. The adversary chooses the number of pairs as it goes. But if $S_n$ counts the hits among the first $n$ pairs, then $(1+\sigma_w)^{S_n}\exp(-\sigma_wnn_a\phi)$ is a nonnegative supermartingale that starts at 1. It ever reaches $2^{40}$ with probability at most $2^{-40}$, and $S_n>\mathrm{tail}(n)$ would take it there.

(c) Let there be $A$ Acks, all of them hits, and at most $J$ other hits. If hits remain after stage $j$, then $A>2^jM$. If none remain, all the rows are in and the wallet knows $A$. So it goes on exactly when $A>2^jM$, and this rule does not use $s$. The simulator runs the ledger with a filler's clue, a commitment to a fixed string and a simulated proof in each honest cell. For each window it computes the last stage $j$ from the number of Acks, and runs the PIR's simulator on $2^jM+J$ rows. To pass from the real view to this one, first count an honest payment as acknowledged without running Check, which (a) allows. Acks on the adversary's cells use only In, which the KEM's privacy game answers on cells other than its challenges. Each reply gets a fresh hiding commitment. Now simulate the cells' proofs, hide $k$ by the KEM, and apply part (c) of Theorem (clue primitive).

(d) All hits are fetched in the end, so $s$ enters only through the last stage reached. That takes one of 8 values. The queries show the headers with valid proof of work, and so $n_x$, and the commitments show which cells pay. So the simulator can tell the pairs for which the condition fails. It guesses the stage for those, and acts as in (c) for the others. ∎

#### Two limits on pricing

The symbols in these two theorems are local.

Could we do without the commitment and the block hash, and tie a clue to the note's payee only by a hash of the address, under a key that the sender picks? The hash faces a dilemma. If its value fits only one address, then trying every such key reveals the payee. If it fits others too, then a sender can attach its victim's clue to a note that pays itself. So the key must be too long to search, and then a short clue cannot convey a fresh key to a reader who needs it.

**Theorem (price of a clue).** Consider schemes in which a cell has a note commitment and clue data. The clue data include a context $ctx$ and a value $\hbar=g(adr,\varkappa,ctx)$, for a public function $g$ and a key $`\varkappa\in\{0,1\}^t`$. Neither the clue data nor the reader's test read the note commitment. Validity ties the address that the note pays to the clue data only by that equation, with $\varkappa$ a free witness. Let $\delta_0$ be the probability that an honest cell does not hit.

(a) There are two attackers, each making $2^t$ calls of $g$. The first holds two independent honest addresses, and tells their cells apart with gap $\varepsilon$. The second, with probability $p$, makes a valid cell that pays itself and hits an honest address. Together they satisfy $\varepsilon+p\ge 1-\delta_0$.

(b) Suppose that $\varkappa$ is uniform and independent of the reader's view before the sender's last $\beta$ bits. Suppose also that a hit needs $\varkappa$ to be in a list of at most $\Lambda$ values, computed from that view and those bits. Then $1-\delta_0\le\Lambda 2^{\beta-t}$.

*Proof.* (a) Let *Fit* be the event that some $\varkappa'$ has $g(adr_1,\varkappa',ctx)=\hbar$, and let $p'$ be its probability on an honest cell for $adr_0$. On a cell for $adr_1$, Fit is certain, so testing it has gap $1-p'$. The second attacker makes its own $adr_1$, makes honest clue data for $adr_0$, and searches. On Fit, it proves a note to $adr_1$ with the witness $\varkappa'$. The reader's test sees honest data, so $p\ge p'-\delta_0$.

(b) For a fixed view, the lists for all $\beta$-bit strings hold at most $\Lambda 2^{\beta}$ values between them. ∎

Our ledger rules get around this with the block hash, which arrives after the sender has committed. Their long key is the commitment's randomness, and the reader never needs it.

The second limit bears on unpaid slots. One way to have a slot paid for is to put it on chain from the sender's first message, but then a missing finish is visible. To hide that, we might let someone else close the slot with a *mark* that passes for a finish. But suppose that such marks need no key and deliver nothing, and that real finishes are prompt. Then either the chain shows that a sender vanished, or a miner can use a mark to cancel a sender who is still there.

In our model, a slot is allotted on the sender's first message. It takes one mark, which is valid only once the slot has reached a fixed minimum age. We compare two worlds. An *online* sender's only further message is its finish, which is a mark that delivers. A *vanished* sender sends nothing more. The *public data* are the first message, the chain below the first block that may hold the mark, and other parties' public messages before that block. They have the same distribution in both worlds, jointly with the keys and the note that decide delivery. The validity of a mark depends only on the public data, and marks made without the sender come from an efficient keyless procedure on those data.

**Theorem (paying slots).** In this model, suppose that in the vanished world a mark made without the sender delivers with probability at most $\kappa_0$. Let $\rho_0$ be the probability that an online sender's slot is marked at the minimum age, and let $\varepsilon$ be the largest gap between the worlds for a test on the slot's chain data. Take an attacker that holds the first message, and mines each block with independent probability $\alpha$. Let $x$ be its best probability of giving an online sender's slot a mark that does not deliver. Then

```math
\varepsilon\ge\rho_0-\kappa_0-x/\alpha.
```

*Proof.* In the vanished world, the slot is marked at the minimum age with probability at least $\rho_0-\varepsilon$. So it gets a mark there that does not deliver with probability at least $\rho_0-\varepsilon-\kappa_0$. In the online world, the miner runs the same procedure on the same data, ignores the finish, and puts the mark in its candidate for the first block that may hold it. It wins that block with probability $\alpha$, and the slot takes no second mark. So $x\ge\alpha(\rho_0-\varepsilon-\kappa_0)$. ∎

This leaves room for marks that need a key, marks that deliver, and finishes that are delayed, which make $\rho_0$ small.

#### One reply for each salt

In sign-then-finish, which comes next, the host does not wait for the batch argument. Something else must stop the aggregator from showing it two packings under one salt, and so getting two finishes under one weight. A plain Merkle tree would not do, since the aggregator could put the ticket in two leaves. We use the authenticated search trees of [Buldas, Laud and Lipmaa](https://eprint.iacr.org/2000/027), in which a key has only one path, however the tree was built.

A ticket $T=(u,K')$ has the search key $H(ad,H(T))$. The record with index $\varrho$ has the leaf $H(\varrho,N\text{ keys},N\text{ elements }u_j)$, and an inner node is $H(\text{pivot},\text{left},\text{right})$, in a separate domain. The salt hashes $n$, the root and further fields. A reply consists of the salt's input, a path, and the leaf's two lists.

The sender accepts if all the hashes check, each direction on the path follows from comparing its key with the pivot, all words are canonical, and $u_i=u$ at the first index $i$ that holds its key. It then runs Pack on the list.

**Lemma (unique reply).** Except with probability $Q_H^2/2^{256}$, all accepted replies with the same salt, label and ticket give the same slot $(\varrho,i)$, the same $U$ and the same $P_i$.

*Proof.* Exclude collisions among all oracle answers. The salt fixes the root. A digest on the path has one preimage, which is a node or a leaf. A node fixes its pivot and its children, and the key then fixes which child is next. So by induction, any two replies reach the same leaf. This fixes $\varrho$ and both lists, and $i$ is the first match. Now $U$ and $z_i$ are functions of the salt, $\varrho$ and the list, and $P_i$ is a function of $z_i$ and $K'$. We have used neither the batch argument nor any sorting of the tree. ∎

### Sign-then-finish

In finish-then-sign, the host verifies the batch argument before it finishes, and we prove privacy for only 11 finishes. In sign-then-finish, the host answers a reply that comes with no argument, as often as it is asked. Three changes make that safe.

**One reply for each salt.** Two finishes under one salt, on different packings, would name the payee. The search tree of Lemma (unique reply) prevents that.

**Noise in the finish.** What hides a finish is $[ct]$, for the fixed element $t=(b+a\delta)r+e_2$. That is 32 linear equations in 2,048 unknowns, so at most 64 such masks can be independent and uniform. With noise added, each finish is a Module-LWE sample instead.

**Two sets of forms.** The product that the host computed must be the one that the argument later proves. Five *early* forms, drawn with the salt, let validators check this. They would not do for readers, because five values come to only 155 bits, and a malicious sender who has seen the forms has 320 bits of $y$ to play with. Finish-then-sign meets that with 20 forms. Here the argument comes after $y$, so five *late* forms, drawn once $y$ is fixed, are enough. Readers download only those.

#### The algorithms

As before, $`R_C=\mathbb{Z}_q[X^N]`$ is the subring in which $[x]$ lies.

**The signed cell.** The host runs Pay, and makes the ticket $T=(u,K')$ from the sender's randomness $(r,e_1,e_2,\delta,e')=G(hs,k,ad,dv,sg)$. It also builds an ordinary cell on the same seed $k$. The *bulk* is that cell's ciphertext without its masked diversifier. The signed fields include

```math
dc=H(H(\mathrm{bulk}),H(T))
```

and a public *finish key* $vk$. The secret key $sk$ stays with the host, which derives it from the *session seed*, its randomness for this transaction.

One transaction id then has two versions. The full version shows the bulk and $H(T)$, and the thin version shows $dc$ and a finish message. The host first sends the full version, with its proofs and tickets.

**The root.** The aggregator builds the search tree of Lemma (unique reply), with 64 slots to a leaf. Let $St$ be the tree's digest, and let $S_0$ be the state of the argument once the tickets are committed and pinned. The batch's *root* and salt are

```math
ro=(\log_2 n,\text{height},\text{aggregator},S_0,St,\text{counter}),\qquad\mathrm{salt}=H(ro).
```

Independent streams from the salt give the dithers $\eta$ and $\zeta$, a vector $\alpha\in R_C^{12}$, and the five early forms, each a uniform linear form over $`\mathbb{Z}_q`$ on $(T,\bar{P})$.

**The weight** is made of the digits of $\alpha$. Split each word of $\alpha_j$ into five digits $`\mathrm{dig}_l`$, with place values $g_l$ and radices $B_l=64,64,64,80,96$, whose product is $q-1$. With $\mathbf{1}\in R_C$ the all-ones element, and 60 distinct positions $m(j,l)\in[1,N)$, put

```math
c_{jl}=\mathrm{dig}_l(\alpha_j)-\frac{B_l}{2}\mathbf{1},\qquad c=1+\sum_{j,l}X^{-m(j,l)}c_{jl}.
```

**The finish.** The aggregator replies with $ro$, a path and a leaf. The host runs the sender's tests of Lemma (unique reply), which give its slot $i$, and also checks that the depth of the path and the index of the record fit $n$.

It then repacks the leaf, rounds $U$ by 13 bits, and computes $y$. To $\omega$ it adds noise from a distribution $\chi$, drawn from $G(hs,k,ad,dv,sg,\mathrm{salt},i)$. It stops if there is a stop word in $\alpha$, in the packing, in $P_i+\zeta_i$ or in $\omega$. Otherwise it sends the *finish message*

```math
(\mathrm{salt},i,H(U),y,tg,f^e),
```

signed under $vk$ along with the transaction id and the cell's index. Here $f^e$ holds the values of the early forms on $`(T,\bar{P}_i)`$. The tag $tg$ is 16 bytes of $G(hs,k,ad,\mathrm{salt},i,H(U),y)$, and tells the reader which of its eight keys decoded. All the cells of a transaction finish, or none does.

A filler has a uniform $T$ and a filler ciphertext. It draws $\omega$ by a PRF from $(\mathrm{salt},i)$, and $tg$ by a PRF from the tag's public inputs.

**The batch.** The transcript absorbs the whole of $ro$ and the salt. It then absorbs the commitment to the digits, every $U$, a map of the *listed* slots (those whose finishes it takes), their digests $ld_i=H(i,ad,cm,hdr,dx,y,tg)$, and a hash of all the $f^e$. Only now are the five late forms drawn, from the same distribution as the early ones. For each listed slot, the prover sends their values $f_i^l$ on $`(T_i,\bar{P}_i)`$.

Exactly one cell points at a listed slot, or else none does and the slot is *cut*, with its $ld$, $f^l$ and $f^e$ shown. A transaction is mined in one version and uses at most one batch, which is in the same block.

**The reader,** Dec, first runs the *batch tests*: the root names the batch's size, the argument verifies without $f^e$, the digest $ld$ is rebuilt, and the slot is listed, uncut and pointed at once. Under each group key $s_j$, it decodes

```math
k_j=\lfloor(yG'-\mathrm{pad}(s_j)-G(\mathrm{salt},i)+\zeta_i)/\Delta\rceil\bmod 128.
```

Without branching, it picks the first $j$ whose tag is $tg$, and it accepts exactly when $\mathrm{Chk}(k_j)$ holds with address group $j$. It credits only the version that was mined.

**The key-free check** $\mathrm{Chk}(k)$ does not read any $s_j$. It unmasks $dv$ from $dx$, takes $hs$ and $\mathcal{E}$ from the address group of $dv$, and tests the following.

1. $k$ and $y$ are in range, and the tag is right.
2. Open accepts, under the wallet's $pk$ for $dv$ and the note key $G(k,ad,dv,pk)$.
3. $\omega$ has no stop word, and the late forms on $`(\mathrm{Tk}(k),\ \mathrm{hi}(\omega)-y\bmod 1024)`$ give $f_i^l$.

**Validators** rebuild $ld$ and the signed message from the batch. On every thin cell they run the batch tests, verify the finish signature, and test that $`y<1024`$. They check the values $f^e$ against their hash in the transcript, and against the sum $v_e$ of Lemma (droppable claim).

**The fallback.** The full version becomes valid 35 blocks after the anchor, which is about 20 blocks later than a prompt thin one. It pays twice the fee, by opening a *fee gate*, a commitment to a reserve for further fees (Section A.2 of [the sealed-cell design](../systems/sealed-cell-design.md)). The seed of this gate is a public hash of the cell. Before they sign, signers test the gate, $dc$, and every ticket that they are handed.

#### Two lemmas

The weight has to be small, while Module-LWE wants a uniform multiplier. Making the weight from the digits of a uniform $\alpha$ gives us both, in the way that [Boneh, Lewi, Montgomery and Raghunathan](https://eprint.iacr.org/2015/220) obtain LWE with small multipliers. Let ML be the gap against decision Module-LWE over $R_C$, at rank 12, with a uniform secret, noise $\chi$ and $Q_H$ samples (Definition 4.6 of [Langlois and Stehlé](https://eprint.iacr.org/2012/090)).

**Lemma (masking).** Let $t$ be uniform in $R$, and let the noise be fresh for each salt. On salts with no stop word in $\alpha$, the map from the salt to $[c\cdot t]+\text{noise}$ can be told from a random function with advantage at most ML, even given the oracle for $\alpha$.

*Proof.* Write $`t=\sum_{m<N}X^mt_m`$ with $t_m\in R_C$, so that $`[c\cdot t]=t_0+\sum c_{jl}t_{m(j,l)}`$. Take uniform $\rho\in R_C^{12}$ and $t'\in R$, and put

```math
t_{m(j,l)}=g_l\rho_j+t'_{m(j,l)},\qquad t_0=t'_0+\sum_{j,l}g_l\frac{B_l}{2}\mathbf{1}\rho_j,
```

with $`t_m=t'_m`$ elsewhere. Then $t$ is uniform, and the digits recombine to give $[c\cdot t]=\langle\alpha,\rho\rangle+[c\cdot t']$. For each new salt, the reduction takes $\alpha$ from the first half of a fresh sample, and adds $[c\cdot t']$ to the second half. ∎

Next, one argument has to convince both the validators, who read $f^e$, and the readers, who drop it. The values $f^l$ are among the public values of step 3 of the argument, which gives $\theta$ and $\xi$. Let $\lambda_i$ be $\mathrm{eq}(\xi,i)$ on listed slots, and 0 on the others. For $`x\in\{l,e\}`$ and a member of the list of the committed tables, put

```math
V_x=\sum_i\lambda_i\sum_{m<5}\theta^m\,\mathrm{form}_m^x(T_i,\bar{P}_i).
```

Let $v_l$ be the same sum over the values $f^l$. The prover sends $v_e$ along with $H$, and both $V_l=v_l$ and $V_e=v_e$ enter the merge of step 6. Validators also check $v_e$ against the sum over the values $f^e$.

**Lemma (droppable claim).** Theorem (batch argument) holds for readers, with a relation that covers the listed $f_i^l$, whatever $v_e$ is. It holds for validators with a relation that covers the listed $f_i^e$ too.

*Proof.* For a set with a false listed value, $v_x-V_x$ is a nonzero polynomial of degree at most $4+\log_2 n$ in $(\theta,\xi)$. It is fixed before they are drawn: the $f^l$ are absorbed, and in a clean run the $f^e$ are the one queried input under their absorbed hash. So these claims are among those of step 4 of that proof. For readers, $V_e=v_e$ is one more claim in the merge, and a member that breaks some claim still does. The round that gives the late forms changes no claim. ∎

#### Hypotheses

We take Assumption (argument) for this flow's relation, with error $`\varepsilon_{\mathrm{arg}}`$. It says that the tickets are fixed at the salt query, and that all challenges are oracle answers. An accepted batch has no stop word in $\alpha$, the packing or $P_i+\zeta_i$, and has the true $U$ and $`\bar{P}_i`$. On listed slots it has the true $f_i^l$, and the true $f_i^e$ if it is verified with them. By the last lemma, our argument meets this with the bound of Theorem (batch argument).

**Assumption (noise, sign-then-finish).** Keys are drawn honestly, and the attacker may know them. Consider the slots that hold $\mathrm{Tk}(k)$ for randomness that has already been queried, with the true $U$ and $`\bar{P}_i`$, and the honest $y$ with the sampler's noise. Outside an event of probability $n_WQ_H2^{-290}$ on keys and randomness, a fresh salt query makes some such slot decode wrongly with probability at most $\delta_F$.

We take $\chi$ to be a discrete Gaussian of deviation about $2\cdot 10^5$. With the noise of packing, a typical slot then has deviation $3.3\cdot 10^5$, and the reader tolerates 18 times that. Allowing for the worst keys and randomness outside the event, [we compute](../../code/delivery/lattice-building-blocks/sign_then_finish.py) from sub-Gaussian tail bounds that $\delta_F=2^{-135}$ will do for $n\le 2^{15}$.

The sampler follows [Micciancio and Walter](https://eprint.iacr.org/2017/259). It combines eight discrete Gaussian draws of parameter 34 in three levels, with coefficients (4, 3), (22, 21) and (72, 65). As an integer combination of discrete Gaussians, its output obeys the same tail bound as $\chi$, which is all that $\delta_F$ uses. For privacy, let $\varepsilon_s$ be its distance from $\chi$ in one finish. By Theorem 2.1 of that paper, which is due to Micciancio and Peikert, this is at most $2^{-127}$ plus any error in the draws.

The bounds use six more terms, beside the lattice gaps $`\mathrm{KD}_{\mathrm{r}}`$, $`\mathrm{KD}_{\mathrm{u}}`$, $`\mathrm{RL}_m`$ and ML.

- prf is the cost of replacing all derived keys, seeds and fillers' PRFs by uniform values.
- $e_f$ and $`e_{DK}`$ are the failure and privacy terms of the ordinary KEM, with our 224-bit seeds. They are the errors in its properties DK1, DK2 and DK2′, from Section D.1 of [the sealed-cell design](../systems/sealed-cell-design.md).
- $\varepsilon_n$ bounds the probability that a note commitment on fresh randomness equals a given string. Open also tests 13 zero bits, so a fresh note key opens a given $(cm,hdr)$ with probability at most $2^{-13}\varepsilon_n$.
- $`\varepsilon_{\mathrm{sig}}`$, in Theorem (delivery), pays for signatures. The finish signature must have no use count. With [our stateless hash-based signer](../signing/stateless-hash-signer.md), whose keys have 32 bytes, its Theorem B bounds forgery over all finish keys at once, with the hash as a random function. That is a heuristic here, since the block proof's circuit contains the hash's code. To this we add the sealed-cell design's term for the device's signature and the knowledge error of the block proof.
- CR is the probability that some hashed pair $(cm,hdr)$ opens under two *names* $(k,ad,dv,pk)$ whose note keys were both queried.

#### Acceptance and delivery

The first theorem replaces the reader by one that needs no $s_j$, because it finds the seed among the oracle queries.

**Theorem (key-free acceptance).** Let Dec′ accept a cell that passes the batch tests exactly when $\mathrm{Chk}(k)$ holds for some $k$ whose note key was queried before the call, by anyone other than a reader. Take the argument and noise assumptions, and let the attacker hold all keys. Then Dec and Dec′ differ, in their verdict or in $k$, with probability at most

```math
\varepsilon_{\mathrm{acc}}=\varepsilon_{\mathrm{arg}}+Q_H(\delta_F+nq^{-5}+7\cdot 2^{-128}+n_W2^{-290})+\mathrm{CR}+2Q_H^2\,2^{-13}\varepsilon_n+5Q_H^2\,2^{-256}.
```

A disclosure of a thin version that passes Rule D6 is credited by the payee, except with probability $`\varepsilon_{\mathrm{acc}}+2Q_Hn_W2^{-256}`$.

At $\varepsilon_n=2^{-250}$, $\delta_F=2^{-135}$, $2^{30}$ keys and 4,096 slots, and leaving out CR, the bound reaches 1 at $Q_H=2^{124.9}$. The 16-byte tag gives its largest term.

*Proof.* Exclude a failure of the argument, and the event of CR. Exclude collisions among 32-byte values, and any output that already stood in an earlier input, in a field of its own role and index. A pair of queries has at most two such fields, so the last term covers this. Exclude also that a note key opens a pair $(cm,hdr)$ that was hashed into some $ld$ before the key was first queried. There are at most $Q_H^2$ ways for that to happen, each of probability $2^{-13}\varepsilon_n$. So whenever $\mathrm{Chk}(k)$ holds, the note key of $k$ was first queried before $ld_i$.

Suppose that Dec accepts. That first query might have been a reader's, made while it tried another output. But then the note key stays unknown outside the readers until somebody else queries it, and each reader's call opens under it with probability at most $2^{-13}\varepsilon_n$. Exclude this too. Then Dec′ accepts, with the same $k$ by CR.

Conversely, suppose that Dec′ accepts with $k$. When the late forms are drawn, the transcript already fixes the salt, $U$, $ld_i$ and $T_i$, and hence the true $`\bar{P}_i`$. At most one queried name opens $(cm,hdr)$, so $k$ is fixed too. The difference

```math
D=(\mathrm{Tk}(k)-T_i,\ (\mathrm{hi}(\omega)-y\bmod 1024)-\bar{P}_i)
```

is therefore independent of the forms, and all five vanish on a nonzero $D$ with probability $q^{-5}$ per slot and query. Since $f_i^l$ is true, $D=0$.

The sender's randomness was queried before the salt. Otherwise $(e_1,e')$, whose 6,144 coefficients each take a given value with probability at most 1/2, would have hit one of $Q_Hn$ fixed tickets, which the last term absorbs. So the noise assumption applies, and $k_j=k$ for the address group $j$ of $dv$.

Dec picks another group only if two of the eight tags, at the points $`(hs_{j'},k_{j'})`$, agree. These points are distinct, since equal entries would need 2,048 error coefficients to match, which the last term also absorbs. They are fixed by the keys, the dithers and the tag's public inputs. So each tag query agrees with an earlier partner with probability at most $7\cdot 2^{-128}$.

For a disclosure, exclude second preimages. Then the shown $fp$ fixes the payee's $(dv,sg,pk,\mathcal{E})$, and an issued address carries the entry of the group of $dv$. So the verifier's tests are Chk, its own query for the note key counts, and Dec′ accepts. Dec is a function of the keys and the chain, so it does not matter whether the payee reads before or after the disclosure. ∎

For delivery, we need an honest finish to pass Chk, although the host computed it from a leaf that it could not compare with the committed tickets. This is the job of the early forms.

**Theorem (delivery).** Take the argument and noise assumptions. Let the host and the address be honest, and everyone else malicious. Let $`\varepsilon_{\mathrm{sig}}`$ bound the probability that a valid block holds an unsigned finish message or altered signed fields, including the soundness error of any proof that carries the signatures. Then a thin cell in a valid block is missed with probability at most $`\varepsilon_{\mathrm{sig}}+\varepsilon_{\mathrm{acc}}+Q_Hnq^{-5}`$. Off collisions, a full one is missed with probability at most $`\varepsilon_{\mathrm{sig}}+e_f`$.

*Proof.* For a full cell, the signed $dc$ fixes the bulk. For a thin one, the mined finish message is one of the host's, so the batch has the salt, $i$ and $U$ that the host used.

The nodes under $St$ were queried before the salt, and at most $n$ positions lie at the tested depth. The $u$ at each position matches at most one randomness query, made before its leaf, since $e_1$ has 2,048 unpredictable coefficients ($`\varepsilon_{\mathrm{acc}}`$ absorbs the exceptions). So the host's $(T,\bar{P})$ and the batch's $`(T_i,\bar{P}_i)`$ are functions of earlier data and of the salt's other streams. The early forms agree on them, so they are equal, except with probability $q^{-5}$ per slot and salt. Then the true $f_i^l$ is the value that Chk computes, and Chk meets no stop word because the host met none. So Dec′ accepts. ∎

#### Privacy

The attacker holds all issued addresses and their entries. It gets $n_C$ challenge cells on distinct labels, each in its full version and with its ticket, but without proofs or note keys. It gets $j$ finishes in all, on any replies that it likes. In the ideal world, each ticket, ciphertext and finish is a filler's, and the note key is uniform.

The attacker can also have cells read. The answers are *merged* over wallets, meaning that they do not say which wallet accepted. It has $Q_D$ calls to Dec, which refuses any tuple $(ad,cm,hdr,dx,\mathrm{salt},i,H(U),y,tg)$ that the challenger made. For full versions it has In, which refuses a challenge cell's pair of label and ciphertext.

**Theorem (privacy).** Take the argument and noise assumptions, and let $n_A$ count wallets and addresses. The attacker's advantage, as a gap between the real and ideal worlds, is at most

```math
\begin{aligned}&2\varepsilon_{\mathrm{acc}}+4\,\mathrm{prf}+3n_W\mathrm{KD}_{\mathrm{r}}+3n_C(2n_W\mathrm{RL}_2+\mathrm{ML}+\mathrm{KD}_{\mathrm{u}})+3e_{DK}+2j\varepsilon_s\\&\quad+4Q_D(\varepsilon_n+2^{-128})+Q_H(n_C2^{-222}+n_A2^{-254})+5Q_H^22^{-256}.\end{aligned}
```

At the values above, the terms in $Q_H$ reach 1 near $2^{124}$, leaving out CR and $`e_{DK}`$. Outside $`e_{DK}`$, the largest factor on a lattice term is the $6n_Cn_W$ on $`\mathrm{RL}_2`$. It is about $2^{68}$ for $2^{30}$ keys and $2^{35}$ challenge cells, which is ten years at 100 payments per second. The block size of 654, or $2^{191}$ at core-SVP rates, prices the instance before that loss.

*Proof.* We take the payee out of the real world in seven steps. Stars mark the values of a challenge cell.

1. Replace derived keys by uniform ones, and Dec by Dec′. Refuse any $dv$ that was not issued: its $sg$ is unread, so the sender's randomness is fresh and $D=0$ is out of reach.
2. Each $s$ now occurs only in $(b,K)$. Make $b$ uniform by $`\mathrm{KD}_{\mathrm{r}}`$, key by key on the common $(a,w)$.
3. At each $`(k^{*},ad^{*})`$, draw the sender's randomness, the noise, the tags and the mask of $dv$ independently of the oracle, and let Dec′ skip $`k^{*}`$ there. This changes nothing until the event Ask, defined below. Replace the sampler by $\chi$.
4. For each challenge cell, guess the payee's key and set $`b=b'-a\delta^{*}`$. By $`\mathrm{RL}_2`$ on $(a,b')$, both $`u^{*}`$ and $`t^{*}=(b+a\delta^{*})r+e_2`$ become uniform.
5. By Lemma (unique reply), a salt gives one $(i,U)$ and hence one $\omega$. By Lemma (masking), all the $\omega$ become uniform, so the host stops as a filler would. The values $`\bar{P}_i`$ and $f^e$ and the host's tests are public functions of the ticket and the reply, and $sk$ is independent.
6. Now $`\delta^{*}`$ occurs only in $`K^{\prime *}`$, which becomes uniform by $`\mathrm{KD}_{\mathrm{u}}`$.
7. The ticket and the finishes no longer depend on $`k^{*}`$. By DK2, replace the ordinary ciphertext and the note key with a filler and a uniform key. The reduction makes one entry for each class of addresses that share a KEM key, and runs Dec′ on issued addresses.

Ask is the event that one of three things happens. The attacker queries a value detached in step 3, or a note key at $`(k^{*},ad^{*})`$. Or an unrefused call at $`ad^{*}`$ matches a tag that has not yet been used. Or such a call opens another $(cm,hdr)$ under the challenge cell's note key. These cover every altered tuple, since another $hdr$ beside $`cm^{*}`$ names another value and so a fresh commitment, and another $dx$ names a note key that only the attacker could have queried.

The reductions of steps 4 to 6 know $`k^{*}`$, and that of step 7 can test a queried $k$ by its note key for the challenge cell. So they can all detect Ask, and we bound it in the last world, at the price of counting these steps twice. There Ask means guessing a fresh tag, a fresh commitment or a uniform 32-byte key. To reach the ideal world, undo the ideal addresses and oracle of DK2, which costs the third $`e_{DK}`$, and then steps 2 and 1. ∎

#### The ledger and the host's memory

Here is a sketch of why the rest of [the sealed-cell design](../systems/sealed-cell-design.md) survives. Take a valid chain, strip its roots, batches, finish messages and finish signatures, and read $dc$ and $vk$ as free signed fields. No proved fact, signed message or transaction id reads the bulk, so the witnesses are those of a sealed-cell chain. Given witnesses, that design's theorems on supply integrity and spend authority then carry over (Theorems S, A, B, H and R(a) in its Appendix B). This assumes that witnesses can still be extracted when the finish signatures are checked inside the *block proof*, which covers a block's transactions. Replacing a transaction's finish messages costs $`\varepsilon_{\mathrm{sig}}`$, and a note is guaranteed to be spendable only at the full version's height and fee.

The tickets, the finishes and both versions are functions of the session seed and of the messages received, and the seed's derivation reads every option chosen for a cell. The privacy theorem allows any number of finishes. So copying a host, rolling it back or running two at once gives an attacker nothing more, provided that the finish signature has no use count. A host that loses its session leaves the full version to be mined. Whoever can derive $sk$ can sign a false $y$, and so spoil the delivery.

### Mine-then-finish

To make senders pay for their slots, we can mine the cell first. Here is a sketch of the rules.

1. A cell is mined in its full version, at height $t$. Half of its fee goes to that miner, and the other half is held.
2. A root lists mined, unsettled cells in chain order, and a host takes the first slot with its label. A batch needs a minimum number of finished cells, and its block carries their finish signatures in the block proof.
3. A cell *settles thin* if a valid batch maps it within 16 blocks. The held half then goes in equal shares to the root's aggregator and the batch's miner, as notes labeled by the root alone. Otherwise the cell *settles full*, and that half is burned.
4. Nodes keep the bulk until the settling block is final, and the list of cells that settled full binds each label to its bulk. Readers credit a cell only when it settles, and by the version that settled.
5. A bit under $fp$ says whether an address has an entry.
6. In a transaction that payer and payees build together, the payer hands each payee its cell, ticket and seed, to be tested as a disclosure on the agreed address. Until that test passes, the payee releases no approval, signature or witness. Its later tests are key-free.
7. A wallet that imports a seed from a payer checks it against the fingerprint that the user showed that payer. The seed never counts as balance or as a receipt, and the wallet refuses it if the cell is unsettled, or if its note or nullifier is already on record.

The ledger sketch above applies here too, if we read the burns and the shares as coinbase items.

**Proposition (mine-then-finish).** Under these rules:

(a) Every listed slot is a mined cell whose fee is paid, though a miner's own cell costs it at most half the fee.

(b) Assume that Theorem (delivery) holds for this kind of root. Then an honest host's payment to an honest address is credited by height $t+17$ of any valid chain, except with that theorem's error plus $e_f$.

(c) If consensus pays a sender for finishing, and the finish leaves through one party, then that party can void the reward.

(d) If no other sender finishes, a sender with fewer cells than the minimum batch gains nothing by finishing.

*Proof.* (a) The validity of a root is judged against the chain, and the miner keeps the first half of the fee. (b) The cell settles by $t+16$. Apply Theorem (delivery) if it settles thin, and DK1 if it settles full. (c) With the finish dropped, the chain is distributed as when the sender is silent, and consensus reads only the chain. (d) No valid batch maps the sender's cells. ∎

### Packing over modules

Packing does not need one large ring. Take any power-of-two degree $d=NC$ with $C\ge 2$, an odd $q$, the map $\tau:X\mapsto X^{1+2C}$, and a gadget $g$ of $\ell$ digits. At rank $\kappa$, let $\mathbf{W}\in R^{\kappa\ell\times\kappa}$, $`\mathbf{G}=I_{\kappa}\otimes g`$ and $L(s)=\mathbf{W}s+\mathbf{G}\tau(s)$.

**Lemma (packing at any rank).** Run Pack on vectors $v_i\in R^{\kappa}$, with $\mathbf{G}^{\top}x$ in place of $\langle g,x\rangle$ and $\mathbf{W}^{\top}x$ in place of $\langle w,x\rangle$. Then for every $s\in R^{\kappa}$, and so for any number of keys at once,

```math
[\langle s,v_i\rangle]=[\langle s,X^{-i}U\rangle]+[\langle L(s),z_i\rangle]+[\langle\tau(s),\epsilon_i\rangle].
```

*Proof.* The proof of Lemma (packing), applied to vectors, gives $v_i=X^{-i}U+\mathbf{W}^{\top}z_i+\tau^{-1}(\mathbf{G}^{\top}z_i+\epsilon_i)$. Take the inner product with $s$, and use $[\tau x]=[x]$. ∎

For some shapes, the key-dependent assumption over modules follows from one over a ring, in which the attacker sees $\kappa$ encodings of each digit where our addresses show one.

**Lemma (ring to module).** Let errors and secrets have independent, identically distributed, symmetric coefficients, and let $\kappa$ divide $d$. Suppose that a key-dependent game is hard at degree $d$ for the automorphism $`\tau_{\gamma}:X\mapsto X^{\gamma}`$, with $\kappa$ encodings of each of $\ell$ digits, and $\kappa$ samples. Then the same game is hard at degree $d/\kappa$ and rank $\kappa$ for $Z\mapsto Z^{\gamma}$, with the encodings $L(s)+e$ above and $\kappa$ samples.

*Proof.* Put $Z=X^{\kappa}$, and write $`s=\sum_{m<\kappa}X^ms_m(Z)`$ and $m\gamma=\kappa j+m'$ with $`0\le m'<\kappa`$. Since $\gamma$ is odd, $m\mapsto m'$ is a bijection. So component $m'$ of a fresh encoding $`ws+g\tau_{\gamma}(s)+e`$ is

```math
\langle w',s\rangle+gZ^js_m(Z^{\gamma})+e_{m'},
```

where $w'$ lists the components of $w$, each times 1 or $Z$, and is uniform. Divide by $Z^j$, which preserves the distribution of the error. Use one encoding for each $m$ and digit, and one component of each sample. Uniform values stay uniform. ∎

#### Two rules for the fresh-key tree

The identity in Lemma (colors) joins two nodes under a fresh key. It uses only bilinearity, so it holds for vectors too. The fresh-key tree applies it at every level, and so needs no key-dependent encoding.

A record of $N$ slots now has $N_0$ slots of each of $n_c$ colors, and the packing reads them all. If a reply fixed only the sender's own color, an aggregator could get two finishes under one salt, and name the payee much as in part (d) of Theorem (cost of a second message). Two rules prevent that.

**Rule M1 (a leaf fixes the whole record).** The digest $rec$ hashes the record's index $\varrho$, and all $N$ of its search keys and vectors $u$. Each color $\beta$ has a search tree $`St_{\beta}`$ of depth $\log_2(n/N)$, in which a leaf hashes $\beta$, $\varrho$, the record's search keys of that color, and $rec$. The digest $St$ hashes all the $`St_{\beta}`$. The host tests the path, the leaf and $rec$, and takes the slot $N\varrho+N_0\beta+i$ for the first match $i$.

**Rule M2 (the label fixes the color).** The color $\beta=H(\mathrm{color};ad)\bmod n_c$ is computed inside Tk. Readers, verifiers of disclosures and validators all refuse a slot of another color.

Off collisions, the salt, label and ticket then fix the slot and the packing. The label fixes $\beta$, the salt fixes $`St_{\beta}`$, and the search key leads to one leaf. That leaf fixes $\varrho$, $i$ and $rec$, and $rec$ fixes every list that the packing reads. The test in M2 is public, so Dec and Dec′ agree on its refusals, and past it a ticket $T_i=\mathrm{Tk}(k)$ has its slot's color.

Given an argument and a noise bound for the tree, do the three theorems on sign-then-finish carry over? We leave that open. Junk cells can still choose their color by trial, and no rule prevents it.

### The holders' flow

Here the sender uploads $(u,K',t)$ and leaves, and three holders answer in its place. Recall that

```math
t=br+e_2+\delta u+\Delta k+\mathrm{enc}(\rho),
```

with $\Delta=(q-1)/16$. Everything that a holder needs for a payment travels with the upload, in a *box* encrypted to its KEM key, which is why it keeps no state. A record comes with five arguments. One proves the packing, and is the only one that readers check. A second, also the aggregator's, ties the packed values to the signed uploads. The other three are the holders' proofs of their answers.

#### The holders' algorithms

An entry has two keys, each of which carries half of a seed of 64 four-bit symbols. We write the formulas for one key. The second repeats $(s,b,K,t,K',e_2,e',\delta,\rho,e_h)$, with independent values, on the same $(r,u,U,z)$.

The roster $rs$ names the network, the parameters and the holders' KEM keys, and is a function of the anchor. The arguments evaluate the PRG and the hashes inside $hx$ below, so these are fixed functions and not oracles.

**The sender** checks $rs$ against the anchor and runs Pay. It takes $(r,e_1,e_2,e')=G(k,ad,rs,H(\mathcal{E}),dv,sg)$. A second oracle $G_1(k,ad,rs)$ gives a seed for each holder, and the randomness for encrypting it. A PRG expands $`\mathrm{seed}_h`$ to $(com_h,\delta_h,\rho_h,\kappa_h)$. Here $com_h$ is a collision-resistant commitment to the seed, $\delta_h$ is distributed like a secret key, $\rho_h$ is uniform in $R_C^{12}$, and $\kappa_h$ is a PRF key. Put $\delta=\sum\delta_h$ and $\rho=\sum\rho_h$.

Box $h$ encrypts $`\mathrm{seed}_h`$ under the label $(rs,ad,com_h)$. With $ct$ the ordinary ciphertext of $k$, the signed digest is

```math
dg=H(ct,dx,hx),\qquad hx=H(\text{boxes},com,H(u),H(t,K')).
```

A payer may opt out by setting $hx=G(\mathrm{off};k,ad,rs)$, which no record can list. An address with no entry accepts only this.

**The batch.** The salt hashes $rs$, the nonce, the batch's size and layout, a Merkle root of the encoded list of all the $u$, and another for all the $K'$. It also hashes a digest of all $(H(u),\text{boxes},com)$, and a digest of the *cell list*, which holds every $(ad,cm,dx,dg)$. It gives $\eta$, $\zeta$ and a uniform $\alpha\in R_C^{12}$. We split each word of $\alpha$ with the radices 64, 64, 64, 80, 96 and their place values $g_l$, into centered digits, so that $`\alpha_j=\sum_{l<5}g_lc_{jl}`$. With the positions $m(j,l)$ of sign-then-finish, put

```math
c=1+\sum_{j,l}X^{-m(j,l)}c_{jl},\qquad\mathrm{enc}(\rho)=\sum_{j,l}X^{m(j,l)}g_l\rho_j,
```

so that $[c\cdot\mathrm{enc}(\rho)]=\langle\rho,\alpha\rangle$.

**A holder** checks that all words are canonical, that all labels differ, and that it can recompute the root of the $u$ and the salt. It also refuses if $\alpha$ or Pack meets a stop word, or if any of its boxes fails to open to a seed with the stated $com_h$. For each slot it answers

```math
a_h=\mathrm{pad}(\delta_h)+\langle\rho_h,\alpha\rangle+e_h,
```

where $e_h$ is noise uniform on $[-2^{19},2^{19})$, drawn from $\mathrm{PRF}(\kappa_h;\mathrm{salt},i)$. The randomness of its argument derives from a separate key, the whole input, the prover's code and fresh bits. Copies of a holder must agree bit for bit in Pack.

**The record.** The aggregator computes $W=[c\cdot t]-\sum_ha_h$, and from it $y$ as in Rule D2. The element $U$ is $B_0$ rounded in steps of $2^{15}$. After the salt, the transcript absorbs $W$, the digits, $U$ and $y$. A challenge $\varphi$, consisting of five uniform linear forms over $`\mathbb{F}_q`$, then gives the fingerprint $`f_i=\varphi(u,K',W)`$.

**The reader,** Read, first runs the *public tests*: the packing argument verifies, values are in range, the cell list is the one inside the salt, its labels differ, and this cell is listed. Under each group key it decodes a seed $k'$ from $y\gamma-\zeta_i-\mathrm{pad}(s)$, and unmasks $dv$. Without branching, it picks the address group that holds $dv$ and opens $cm$. It rebuilds $(u,K')$ and

```math
W^{*}=[c(br+e_2+\delta u)]+\Delta k'-\sum_h(\mathrm{pad}(\delta_h)+e_h).
```

It passes exactly when $`\varphi(u,K',W^{*})=f_i`$, $cm$ opens, and $dv$ lies in the group. A seed may be found by Read or from $ct$. Either way, the *credit test* requires that Open accepts and that $dg$ can be recomputed from the seed.

**Validators** run the public tests and the roster test, and check all five arguments and $dg$. They also check that words are canonical, that a cell is listed only once and within a time limit, and that the batch has a minimum size. They drop $ct$ and $hx$ when the record is 1,280 blocks deep.

**A disclosure** must pass Disc and the credit test, run from the address, the entry and the seed, and $dx$ must mask the $dv$ of that address.

#### What we prove

**Assumption (five arguments).**

- (P) From the queries made before a salt query, an extractor fixes one list of pairs $(u,K')$, and from those made before $\varphi$ it fixes $W$. Except with probability $\varepsilon_P$, two things hold. Whenever a root is the honest encoding of a canonical list, that list is the extracted one. And an accepted record has no stop word, and has the true $U$, $y$ and $f$ for the extracted values.
- (D) Except with probability $\varepsilon_D$, acceptance of the other four arguments gives openings of $hx$ and of each $com_h$, for which $(u,K',W)$ and the answers follow the formulas above and give $f_i$.
- (Z) A holder's arguments are zero-knowledge, with total error $\varepsilon_Z$.

The packing relation of (P) consists of the same kinds of claim as the record relation: equations of Pack, products, ranges and linear forms. So let the packing argument be that of Theorem (batch argument), with three changes. The lists of $u$ and of $K'$ are pinned together before the salt, which hashes the pin too. The list of $W$ is committed and pinned in the same way after the salt and before $\varphi$, and is extracted there, which adds one round with the pin's error. The forms are those of $\varphi$, and $y$ is a public top digit, as the high part of $U$ is. That part now sits above 15 low bits, and Ver tests $\alpha$ for the stop word of its centered split, which is not $q-1$. The lower digits take a few more tables, which leave the algebraic rounds within their bound. The proof then gives $`\varepsilon_P\le Q_H2^{-128.5}+3Q_H^2/2^{256}`$. For the first clause of (P), let the extractor output a committed word's message whenever that word, taken alone, is a codeword. Such a word is the only member of its own list, so this changes nothing for accepted records. Parts (D) and (Z) are the knowledge soundness and zero knowledge of arguments for circuits. For arguments with round-by-round knowledge error $2^{-128}$, compiled as in that proof, $`\varepsilon_D\le Q_H2^{-128}+3Q_H^2/2^{256}`$. Theorems 2 and 5 of [our hiding proof for BLAKE3 circuits](../zero-knowledge/hiding-binary-iop.md) give both errors for one such argument, in terms of its shape. There the extractor may return a simulation trapdoor in place of a witness, so $\varepsilon_D$ also counts the probability of finding one. The simulator holds a trapdoor as advice, so the gaps in part (c) of the theorem below are then taken against non-uniform attackers.

**Assumption (noise, holders).** Let the attacker hold all keys. Consider the slots that hold the values of a seed whose randomness was queried before the salt. The total probability that any of them decodes wrongly is at most $\varepsilon_N$.

We bound this as for sign-then-finish, but take the shift $\delta$ and the masks $e_h$ at their worst, since they come from fixed functions. For $n\le 2^{15}$, [we compute](../../code/delivery/lattice-building-blocks/holders.py) that $\varepsilon_N=Q_H(2^{-179}+n_W2^{-290})$ will do.

**Theorem (holders).** Take both assumptions, and model $cm$ as an oracle's value on $(k,ad,dv,pk)$. For this theorem, put

```math
\varepsilon_1=\varepsilon_P+\varepsilon_N+Q_Hn2^{-150}+3Q_H^2n2^{-256}.
```

(a) *There is no key oracle, even if all holders are malicious.* Let Read′ pass exactly when the following hold. The public tests pass. Before the salt, someone other than a reader queried a name $(k,ad,dv,pk)$ with value $cm$, where $pk$ is the wallet's key for $dv$. The field $dx$ masks $dv$, and the extracted $(u,K',W)$ are the values of $k$ at that address. Then Read and Read′ differ with probability at most $\varepsilon_1$.

(b) *No payment is silently missed, if just the sender and the payee are honest.* A cell listed in a valid record is missed with probability at most $\varepsilon_1+\varepsilon_D$, plus that of a collision, an opening of an opted-out $hx$, or a forged signature. A disclosure that passes is credited, except with that probability plus $e_f+2Q_Hn_W2^{-256}$.

(c) *One honest holder gives privacy.* The attacker holds all issued addresses and entries, and the other holders' keys. It gets $n_C$ challenge uploads on distinct labels, without cell proofs or note keys. It may make any number of calls to the honest holder, and to the credit test merged over wallets, whose answers at a challenge's label are withheld in both worlds. A filler has uniform $u$, $cm$ and $dx$, uniform $t$ and $K'$ for both keys, a filler ciphertext, and boxes of fresh seeds. The advantage in telling real uploads from fillers is at most

```math
\begin{aligned}&2(\varepsilon_1+\varepsilon_Z+2\,\mathrm{prf}+2n_W\mathrm{KD}_{\mathrm{r}}+Q_Hn_W2^{-254})\\&\quad+3\big(e_{DK}+n_C(\mathrm{CCA}+\mathrm{PRG}+\mathrm{PRF}+n_W\mathrm{RL}_3+2\mathrm{ML}+2\mathrm{KD}_{\mathrm{u}})+Q_Hn_C2^{-247}\big).\end{aligned}
```

Here ML is taken at the distribution of $e_h$, and CCA is the advantage against the holders' KEM, including its failure rate. The honest holder is one KEM key, fixed at the start. If the attacker instead corrupts up to two holders of one roster as it goes, a guess of the one that is left multiplies the bound by 3.

(d) *If all holders are corrupt, the contents stay hidden but the payee does not.* Keys derived from $k$ remain pseudorandom, within the bound of (c). But whoever also holds the entry, and a recorded $K'$ with its boxes, finds that $K'-K-L(\delta)$ is short, which names the payee's address group.

As for the clue, the term $3Q_H^2n2^{-256}$ brings $\varepsilon_1$ to 1 at $Q_H=2^{121.2}$ for 4,096 slots and at $2^{119.7}$ for $2^{15}$, and the bound of (c) half a bit sooner.

*Proof.* (a) Suppose that Read passes with $k'$. If the query for its $cm$ came after the salt, or if only readers made it before, then a value unknown outside the readers has hit one of $Q_Hn$ fixed ones. Otherwise, off collisions, $(k',dv,pk)$ is the only name under $cm$. Its values and the extracted ones are then independent of $\varphi$, so a nonzero difference passes with probability at most $`q^{-5}<2^{-150}`$ per slot and query. The test of the address group ties $dv$ to the entry, and so Read′ passes.

Conversely, suppose that Read′ passes. We may let each randomness query also query $G_1$ at its point. The randomness precedes the salt, or else fresh errors have hit a fixed ticket. Now use $br+\delta u=(s+\delta)u+er-se_1$ and the packing identity for $s+\delta$. Since $\langle\rho,\alpha\rangle$ cancels, we get $W-P_i=\mathrm{pad}(s)+\Delta k+\text{noise}$. So $k$ is decoded, and it is picked because no other name lies under $cm$.

(b) The signature, the roster test, collision resistance and (D) give the honest upload, honest answers, and $`W=W^{*}`$ with fingerprint $f_i$. These values are fixed by the salt, and have the same fingerprint as the extracted ones. So they are equal, and Read′ passes. In a disclosure, $fp$ fixes the whole address, so $dg$ is that of an honest upload. Then either $ct$ decrypts, or it was dropped under a valid record.

(c) Stars mark the values of a challenge upload.

1. Make derived keys uniform and pass to Read′. Refuse any $dv$ that was not issued, whose $sg$ and $pk$ are unread. Then simulate the honest holder's arguments. Off collisions, a holder that recomputes the root of a canonical list sees only one list for each salt, and distinct labels give one slot. So a seed meets one pad for each salt.
2. Make each $b$ uniform by $`\mathrm{KD}_{\mathrm{r}}`$.
3. Draw the sender's randomness, $G_1$ and $cm$ at $`k^{*}`$ independently of the oracle. This changes nothing until $`k^{*}`$ is queried.
4. By CCA security, put junk in the honest holder's box, and answer for it from a table. That holder's $com_h$, $\delta_h$, $\rho_h$ and $e_h$ become fresh.
5. The element $t$ is $br+e_2$ plus a function of $u$ and other randomness. So with the payee guessed, $`\mathrm{RL}_3`$ makes $u$ and both keys' $t$ uniform. Now $`k^{*}`$ occurs only in $(ct,dx)$. Apply DK2′, which also bounds the probability that $`k^{*}`$ is queried, since the note key lets us test for it.
6. At each salt, take $\alpha$ from one Module-LWE sample. The sample masks the one value $\mathrm{pad}(\delta_h)$, so the honest holder's answers become uniform.
7. Now $\delta_h$ occurs only in $K'$, which becomes uniform by $`\mathrm{KD}_{\mathrm{u}}`$.

To reach the fillers, undo steps 6 and 4, the ideal addresses of DK2′, and steps 2 and 1.

(d) Use step 1 without the simulation, and steps 2, 3 and 5. For the last claim, $K'-K-L(\delta)=e'$. ∎

### Quantum queries

The classical proof of key-free acceptance reads the attacker's queries, to find both the seed and the tickets. Queries made in superposition cannot simply be read. For sign-then-finish we can count instead: so few seeds open any given commitment that the late forms can be expected to reject every wrong one.

We use the model and Sections K1 to K6 of [our lemmas on quantum oracles](../quantum-proofs/quantum-oracle-kit.md). The main tool is the *compressed oracle* of [Zhandry](https://eprint.iacr.org/2018/276), which keeps a quantum record of the queries, called the database. Suppose that one new entry changes whether the database is bad with probability at most $p$, its *flip density*. Then $T$ queries lead to a bad database with probability at most about $6T^2p$ (K4c and K4e). Lemmas E, Fl, O, P and S and Theorem QM are those of [the quantum proofs for the delivery KEM](delivery-kem-quantum.md).

In this section $T$ counts the attacker's quantum queries, plus $l$ honest calls, and tickets are written $T_i$. Queries for decryptions, finishes and signatures are classical, and readers try $n_S$ tuples. We take $n\le 2^{15}$ and at most $2^{30}$ wallets of 8 keys each. *Tiny* means below $2^{-290}$. There are five hypotheses.

- **(H1)** A round's challenge words, grinding bits and next state are one oracle value on the state, message and nonce, or else independent strings expanded from its 32-byte digest. The vector $\alpha$ comes from the 32-byte salt, and the forms from an input of at most $2^{10}$ bits.
- **(H2)** The root $ro$ is absorbed whole, as the input to one step, and the transcript goes on from the salt.
- **(H3)** For every target and all values of the other fields, the note commitment on uniform expanded randomness equals the target with probability at most $\varepsilon_n=2^{-250}$. A uniform 256-bit value would give $2^{-256}$. This is an assumption on the commitment as computed with BLAKE3.
- **(H4)** The sender's randomness, the noise, the mask of $dv$ and the dither in $\omega$ are values of an extendable-output oracle on their whole inputs. None passes through a short inner seed, or shares an expanded string with the salt's other streams.
- **(H5)** The batch argument, with the droppable claim, is round-by-round sound for each challenge, with error $\varepsilon=2^{-128.5}$, and with error below $2^{-150}$ in the rounds that give the salt and the late forms. Its tables are read downward from their roots in the database, with 0 for a missing entry, and its trees are ideal, with one call per leaf.

H1, H2 and H4 only concern the layout of the hashes, and cost no bytes. The round errors in H5 are those of Theorem (batch argument).

We will hand the attacker the whole table of strings expanded from digests, so bad strings must be rare in that table.

**Lemma (expanders).** Take independent random strings, one for each 256-bit index. Let each of $2^M$ events, with $M\le 2^{40}$, hold for a string with probability at most $p$. Except with tiny probability, every event holds for at most a fraction $1.001\max(p,2^{-190})$ of the strings.

*Proof.* Chernoff's bound, at a mean of at least $2^{66}$, gives $\exp(-2^{44})$ for one event. Take a union bound. ∎

**Theorem (quantum acceptance).** Assume H1 to H5. Among the slots of Assumption (noise, sign-then-finish), assume that a salt makes one decode wrongly with probability at most $2^{-151.9}$, leaving aside a fraction $2^{-183}$ of *atypical* pairs of key and randomness. In sign-then-finish, except with probability $\beta$, Dec accepts a tuple that passes the batch tests exactly when Chk holds for some seed. Up to cross terms and terms in $l$ alone,

```math
\beta=42T^22^{-128}+6T^2\max(\varepsilon,\,88nq^{-5},\,2^{-151.9})+6nT^32^{-256}+T^22^{-148}.
```

[We compute](../../code/delivery/lattice-building-blocks/sign_then_finish.py) that the noise meets this hypothesis, and that $\beta$ reaches 1 at $T=2^{61.2}$. A 17-byte tag and $\varepsilon=2^{-132}$ would raise that to $2^{64.4}$, at $n\le 2^{13}$.

The honest calls alone contribute $\beta$ at $T=l$, about $`(42+6/\sqrt{2})\,l^22^{-128}\approx 46\,l^22^{-128}`$, where $l$ is at least $8n_S$ plus the senders' calls. Each wallet that tries a tuple makes eight calls of its own. If $2^{30}$ wallets all scan 100 payments per second, $l$ passes $2^{61.2}$ within 37 days. So we read the bound for one wallet. The calls of other readers then drop out, since they repeat this wallet's batch tests, unmask a $dv$ from a table that the proof hands over, or name another wallet's keys, whose part of each oracle we can hand over too. At eight calls for each tuple, ten years of one wallet's scanning contribute about $2^{-47}$.

*Proof sketch.* Acceptance implies Chk. For the converse, give the attacker all keys, and answer each tuple with the first seed for which Chk holds. This game agrees with the real one until Dec would answer otherwise, and we bound that event here. Under H3 and H4, each of the $2^{254}$ pairs of wallet and seed passes Open on a given string $(ad,cm,hdr,dx)$ independently, with probability at most $2^{-263}$. So 89 of them pass with probability at most $2^{-9\cdot 89}/89!<2^{-1250}$, and there are $2^{704}$ strings. Hence, except with tiny probability, at most 88 pairs pass on any one string. A similar count shows that a ticket is Tk of at most one point.

First, the seed that is named may have atypical randomness. The attacker has to find such randomness by its queries, so we apply Lemma Fl to the oracle for the sender's randomness, whose input names the key. Over $2^{33}$ keys, the largest share of atypical values has mean at most $2^{-150}$, which gives the last term. Fresh randomness meets five forms with probability at most $2q^{-5}$, as in the third case of Theorem (finish-then-sign: delivery and disclosure). So the lemma's $\eta$ is at most $176\,n_Sq^{-5}$, a term in $l$ alone.

The remaining events concern only typical randomness, so to bound them we can hand over all expanded strings, and the table of $G$ in every domain but that of the tags. Compress the oracles of the transcript, the trees and the salt. Call a database bad if it holds any of the following:

- a collision, or an output inside an earlier input;
- a round of the argument that leaves the doomed state, and so rescues a false claim;
- late forms that vanish on a nonzero $D$, for one of those pairs;
- a salt that makes a slot with typical key and randomness decode wrongly.

By H5, the argument's own error in the rounds that give the salt and the late forms is below $2^{-150}$. Up to that, and to the factor 1.001 of the last lemma, each oracle value has only one role, so we take the largest flip density in place of their sum. It is $\varepsilon$ that decides this maximum, and the table of Theorem (batch argument) has room for the factor. K4c and K4e then give the second and third terms. Outside these events, Chk forces $D=0$ and $k=k_j$. Finally, compress the oracles of the tags and of $H(U)$. A tag has seven partners, which gives the first term. No ticket is ever extracted. ∎

A disclosure adds the cost of a search for the full $fp$ and for $H(\mathcal{E})$, by K2.

#### Privacy against quantum queries

Lemma (masking) plants a fresh Module-LWE sample at every salt, and a quantum attacker can query all $2^{256}$ salts at once. We have two replacements. The first needs no assumption, but limits the number of finishes. The second allows far more, by building every $\alpha$ as a sum from a few tables of samples, an idea close to the domain extension of [Döttling, Malavolta and Pu](https://eprint.iacr.org/2020/1508).

**Lemma (counted finishes).** Let $\alpha$ be one oracle value for each salt. Let $\mu$ bound the probability that any $`c_{jl}`$ takes a given value in a given factor of $`R_C\cong\mathbb{F}_q^{32}`$. Suppose that each ticket has a uniform $t$, and is finished on at most $\kappa$ salts without a stop word. Then the values $[c\cdot t]$ at distinct salts are within $192\kappa T^{\kappa+1}\mu^{62-\kappa}$ of uniform, plus a tiny term.

[We compute](../../code/delivery/lattice-building-blocks/sign_then_finish.py) $\mu\le 2^{-30.906}$, which is essentially $1/q$. So for $\kappa=18$ finishes and $T\le 2^{65}$, the distance is below $2^{-113}$.

*Proof.* In each factor, a weight is a vector of 61 entries, of which the first is 1 and the others are independent. Finishes are classical, so we can sample $t$ lazily. A new value is then uniform, unless its vector lies in the span of the ticket's earlier ones, and we bound that event in the uniform world. Call a database bad if, in some factor, it has a dependent set of at most $\kappa$ vectors. Lying in the span of fewer than $\kappa$ vectors forces at least $62-\kappa$ of the free entries. So the flip density is at most $32\kappa T^{\kappa-1}\mu^{62-\kappa}$, and we apply K4c and K4e. ∎

For the second lemma, the reduction sums $\alpha$ from $v$ tables of $r$ samples each. We state it for $\langle\alpha,\rho\rangle+\text{noise}$, and the change of variables in the proof of Lemma (masking) carries it to $[c\cdot t]+\text{noise}$.

**Lemma (planted sums).** Let $v$ and $r$ be positive integers. Let there be $T$ queries to the oracle for $\alpha$ on 256-bit salts, counting those made for finishes. Let each of $n_C$ tickets have its own uniform $\rho\in R_C^{12}$ and at most $q_F$ classical finishes, with continuous Gaussian noise of deviation $\sigma$ followed by discrete Gaussian rounding. Let $`\mathrm{ML}^{*}`$ be the Module-LWE advantage with $vr$ samples and continuous Gaussian noise of deviation $\sigma/\sqrt{v}$, for quantum attackers that have time about $v(r+T)$, quantum-accessible memory and a private random oracle. Then, given the oracle for $\alpha$, the values $\langle\alpha,\rho\rangle+\text{noise}$ at distinct salts can be told from uniform with advantage at most

```math
n_C(\mathrm{ML}^{*}+vq_F^2/r)+(2n_C+2)p_0,\qquad p_0=\sum_{2\le j\le 2T}\binom{2^{256}}{j}\left(\binom{r}{\lfloor j/2\rfloor}\Big(\frac{j}{2r}\Big)^j\right)^v.
```

*Proof.* Draw a private random function $f$ from salts to $[r]^v$, and uniform tables $a_1,\ldots,a_v$ of $r$ entries each. Set $\alpha(x)=\sum_ia_i[f_i(x)]$. Call $f$ good if every set of at most $2T$ salts uses, in some table, an index exactly once. A set of $j$ salts fails only if it uses at most $j/2$ indices in every table, so $f$ is good except with probability $p_0$.

For a good $f$, we can peel off one salt at a time to see that $\alpha$ is $2T$-wise independent. By Theorem 7.1 of [Zhandry](https://eprint.iacr.org/2012/182), any run that reads $f$ only through $\alpha$ is then distributed as with a random oracle, and so its finished salts are independent of $f$.

Now go ticket by ticket. Given tables of samples $(a_i,b_i)$, answer the current ticket by rounding $\sum_ib_i[f_i(x)]$. Real samples give the real distribution and uniform samples the uniform one, until two of the ticket's finished salts share an index. That has probability at most $vq_F^2/2r+p_0$ in each of the two neighboring worlds. ∎

At $T=2^{64}$, $v=12$ and $r=2^{98}$, [the same script](../../code/delivery/lattice-building-blocks/sign_then_finish.py) gives $`p_0<2^{-574}`$. The term $n_Cvq_F^2/r$ is $2^{-94.4}n_Cq_F^2$, or about $2^{-19}$ for the $2^{35}$ tickets of ten years at 100 payments per second, with $2^{20}$ finishes each. Theorem 3.1 of [Peikert](https://eprint.iacr.org/2010/088) relates the lemma's noise to $\chi$.

There are two prices. To handle $2^{64}$ queries, the reduction needs about $2^{102}$ samples and as much time. And each sample has narrower noise, which lowers the [core-SVP block size](../../code/delivery/lattice-building-blocks/sizes.py) of the primal attack from 649 to 481. That block size stands for $2^{127.5}$ quantum operations, only about $2^{26}$ times the reduction's own time, and the factor $n_C$ comes on top. The [Arora–Ge](https://doi.org/10.1007/978-3-642-22006-7_34) and BKW algorithms, which use many samples (see [Albrecht, Player and Scott](https://eprint.iacr.org/2015/046)), cost far more here. With unlimited samples, [their formulas give](../../code/delivery/lwe-diversified-addresses/many_samples.py) $2^{309}$ operations for coded BKW with ideal quantizers, and more than $2^{4700}$ for Arora–Ge. We leave $`\mathrm{ML}^{*}`$ as a symbolic term.

**Sketch (quantum privacy).** Assume H1 to H5, and let the ordinary KEM be wrapped ML-KEM. Follow the classical proof, using Theorem QM and Lemmas S, O and P. Step 1 costs $\beta$ twice, which reaches 1 at $T=2^{60.7}$. After refusing unissued diversifiers, the reductions find $k$ by reading the database of note keys on the few pairs that pass the tag and the forms, at the error of Lemma E. Each such read is one pass over at most $T$ entries, with one rebuilt ticket for each entry that passes the tag. Step 5 uses either of the last two lemmas.

One joint application of K3 detaches the sender's randomness, the tags and the KEM's oracle values at $`k^{*}`$. So the Ring-LWE and KEM terms are first multiplied by the depth of the attacker's queries, and that product enters under a square root. That makes the bound vacuous at $2^{64}$ queries, with as many keys and payments as a real chain has.

### The cost of a second message

Our two-message flows give up several things that we would like a wallet to have. Some of that is forced by the shape of the exchange. Consider any design of the following class.

- A host sends a first message, an untrusted aggregator fixes a root over many such messages, and the host sends a finish. Readers need both the root and the finish.
- If the device has not signed the finish, the transaction is still valid with a filler's finish in its place.
- A root names a block that precedes it, and only the aggregator can prove the record.
- The device signs from its seed, on one approval.

**Theorem (cost of a second message).**

(a) Suppose that any number of senders can complete their transactions with no live peer, and that in every mix such a transaction is $\varepsilon$-indistinguishable on chain from a batched one. Let $`B_{\mathrm{max}}`$ bound the total on-chain bytes of $m$ transactions. Then batching all of them saves at most $`m\varepsilon B_{\mathrm{max}}`$ bytes in expectation, compared with batching none.

(b) If the approval comes before the root, then a host can strand a signed payment. If it comes after, then the chain shows an upper bound on the delay from the root to the approval.

(c) If readers accept only with a proof of the record, then validity reads that proof, or the sender waits for it before its last message, or an aggregator and a miner together can strand a payment.

(d) In our two-message flows, suppose that one ticket is finished twice under the same salt and slot, on packings that give $z_i$ and $`z'_i`$. Then anyone who holds these and both finishes can tell the payee's $K$ from any $\tilde{K}$ for which some word of $`[\langle\tilde{K}-K,z_i-z'_i\rangle]`$ exceeds twice the noise in the difference of the finishes.

*Proof.* (a) Switch the transactions one at a time. A test that outputs 1 with probability $`\text{bytes}/B_{\mathrm{max}}`$ shows that each switch moves the expected bytes by at most $`\varepsilon B_{\mathrm{max}}`$.

(b) If the approval comes first, then nothing signed depends on the finish. The host sends a filler's finish, which is valid and unreadable. If the approval comes after, look at the block that the root names. Its age when the transaction is mined is at least the time from the root to the signature.

(c) Otherwise the aggregator has the cell mined with no valid proof.

(d) By the packing identity for $\delta$, the value $yG'+\zeta_i+[\langle K,z_i\rangle]-G(\mathrm{salt},i)$ is within noise of $[c(br+e_2)]+\Delta k$ plus the finish's own noise, and this is the same for both replies. With $\tilde{K}$ in place of $K$, the two values differ by a further $`[\langle\tilde{K}-K,z_i-z'_i\rangle]`$. ∎

Informally, each of the first three parts forces a choice. A design of this class that saves bytes must either make senders interact, or show which ones did not. It must either leave the finish unsigned, or reveal that the signing key was close at hand. And to keep payments from being stranded, it must either let validity depend on delivery data, or make senders wait. Part (d) is why sign-then-finish needs a unique reply.

### Signatures

We return to the additive signatures, and to their symbols. So $n$ is again the number of rows, $G$ is the gadget matrix, and $H$ is the short vector of the key equation. We call the six-step construction of the main text the *tree*.

Most of what follows rests on two facts about it. An opening that the signer has not released is unpredictable, and at a hashed tag it is hard to find two short openings of one vector. So if we know an opening of every key, then an accepted aggregate must be exactly the weighted sum of those openings, and a forger cannot form that sum while one of them is missing.

#### Conventions

The modulus $q$ is an odd prime, and $D\ge 2$. The matrix $B$ has $m=2w+2\lambda$ columns, so the prefix $M_v$ for a string of length $j$ has $a_j=m+jw$, and $`M_{\mu}`$ has $a=a_D$. The norm $|z|$ is the largest absolute value of an entry.

We put $\mathrm{Box}(r)=[-r,r)\cap\mathbb{Z}$, and draw pads from boxes whose radii are powers of two. The integer solutions of $Mp=u$ form a *coset*, and $`\mathcal{U}_r(M;u)`$ is the uniform distribution on those whose entries lie in $\mathrm{Box}(r)$. If $u$ is a matrix, this applies column by column.

Tags are $\mu=H_1(msg)$, for a random oracle $H_1$. Here $Q_H$ counts the queries to all oracles together, including those of the signers and of the last verification. Two tags collide with probability at most $\mathrm{col}=Q_H^22^{-D}$. The number of openings released is $T$.

$\mathrm{SIS}(\beta)$ is the advantage in finding an integer $z\ne 0$ with $Mz=0$ and $|z|\le\beta$, for a uniform $M$ with $n$ rows and $a+1$ columns. This covers narrower matrices too, since a solution can be padded with zeros. The modulus exceeds $`\beta\sqrt{a}\,\mathrm{poly}(n)`$ for every bound $\beta$ that we use. Likewise $\mathrm{PRG}$, $\mathrm{PRF}$, $\mathrm{LWE}$ and $\mathrm{CR}$ (collision resistance) stand for the advantages of our reductions.

A *key* is the whole statement $`(c,E_0,\ldots,E_{D-2},S_{\mathrm{root}})`$, though we often name it by $c$. The signer derives all of its secrets from the seed, the $R_j$ and $r_0$ included. Two keys are distinct if their statements differ, whatever proofs come with them. A *registration proof* is zero-knowledge and extractable straight-line, that is, without rewinding the prover, even beside simulated proofs of true statements. We write $`\varepsilon_{pf}`$ for the sum of its errors. A result in which $`\varepsilon_{pf}`$ appears assumes such a proof system.

#### Flooding

Take a uniform integer from $\mathrm{Box}(s)$ and add something of size at most $\Gamma$. The distribution moves by at most $\Gamma/(2s)$, so a wide pad hides, or *floods*, a small shift. We need this for a pad $p$ whose image $Mp$ is already public. It still works, provided that every target has some short preimage, because then a large box holds about the same number of points from each coset.

**Lemma (flooding).** Let $M$ have $a'$ columns, and let $\rho$ give every target $u$ a preimage, with $M\rho(u)=u$ and $|\rho(u)|\le\theta$. Let $s>\theta$, and let $p$ be uniform in $\mathrm{Box}(s)^{a'}$.

(i) $Mp$ is within statistical distance $a'\theta/s$ of uniform.

(ii) For a fixed $u$ and a shift with $|\delta|\le\Gamma$, the distribution $`\mathcal{U}_s(M;u)+\delta`$ is within $2a'(\Gamma+\theta)/s$ of $`\mathcal{U}_s(M;u+M\delta)`$.

(iii) $\mathrm{Samp}(u)=p+\rho(u-Mp)$ is within $4a'\theta/s$ of $`\mathcal{U}_s(M;u)`$.

(iv) $`\mathcal{U}_s(M;u)`$ puts mass at most $q^n/(2s-2\theta)^{a'}$ on any point.

*Proof.* Let $n_r(u)$ count the solutions of $Mp=u$ in $\mathrm{Box}(r)^{a'}$. We claim that

```math
(2r-2\theta)^{a'}\le q^n\,n_r(u)\le(2r+2\theta)^{a'}.
```

For the lower bound, the map $p\mapsto p+\rho(u-Mp)$ sends $\mathrm{Box}(r-\theta)^{a'}$ into those solutions. Its output and $Mp$ together determine $p$, so it is at most $q^n$ to one. For the upper bound, the map $(p,u')\mapsto p+\rho(u')$ sends pairs of a solution and a target injectively into $\mathrm{Box}(r+\theta)^{a'}$.

The lower bound gives (iv). It also shows that each value of $Mp$ has probability at least $q^{-n}(1-\theta/s)^{a'}$, which gives (i). In (ii), both distributions are uniform on sets that lie, within one coset, between the boxes of radii $s-\Gamma$ and $s+\Gamma$. So their distance is at most $1-((s-\Gamma-\theta)/(s+\Gamma+\theta))^{a'}$. For (iii), condition on $Mp$ and use (ii) with $\Gamma=\theta$. ∎

We will cite these as flooding (i) to (iv). The short preimages come from the gadget trapdoor of [Micciancio and Peikert](https://eprint.iacr.org/2011/501). It exists only in the proofs: in the scheme, $B$ is uniform and nobody holds a trapdoor.

**Lemma (trapdoor form).** Let $B=[B_0\mid G-B_0Y]$, where $B_0$ is uniform of width $w+2\lambda$ and $Y$ is uniform and binary. Then $B$ is within $w2^{-\lambda}$ of uniform. For every prefix $v$, the vector $\rho(u)=(Y;I;0)G^{-1}(u)$ satisfies $M_v\rho(u)=u$ and has norm at most $w$. And for a uniform binary $r$, the vector $Br$ is within $2^{-\lambda}$ of uniform given $(B_0,Y)$, on average over $B_0$.

*Proof.* The middle claim follows from $B(Y;I)=G$. Since $q$ is prime, $r\mapsto B_0r$ is a universal hash on binary vectors, and $2^{w+2\lambda}\ge q^n2^{2\lambda}$. So the leftover hash lemma applies to each column of $Y$, and to the first $w+2\lambda$ entries of $r$. ∎

#### The tree

**Radii.** Let $\eta$ bound $|H|$. An edge differs from its pad by $(0;Z)+(R_jH^K;H^A)$, whose norm is at most $\Gamma=\kappa w\eta+\eta+1$. The nodes on the last level draw their pads at radius $s'$, and all other nodes at radius $s$, where

```math
s\ge 2^{\lambda}a(\Gamma+w),\qquad s'\ge 2^{\lambda}a\,(D(s+\Gamma)+w+\Gamma').
```

So an upper pad floods the rest of its edge, and the last pad floods the rest of the whole signature. The term $\Gamma'$ leaves room for any later shift that we want to hide. The bound on one opening is $b_1=2s'$.

Each two-input gate multiplies the norm of $H$ by at most $2w+2$. So if the circuits $f_j$ have depth $d'$, we can take $\eta=w(2w+2)^{d'}$. The modulus must exceed all of these bounds, so $\log_2q$ grows with the depth. We let the dimension keep up by taking $n=(\log_2q)^{1/\epsilon}$, and this is the source of the norm bound $2^{n^{\epsilon}}$ in the main text.

**The root relation.** A registration proof need only show that the root and the commitments $E_j$ are well formed. Everything below the root is computed from the PRF keys by fixed circuits, so it is well formed whatever those keys are. We allow the extracted witness to be longer than an honest one by a factor $\varsigma\ge 1$, the *slack*.

A witness for a key consists of bit strings $K_j$, integer $R_j$ and $r_0$ of norm at most $\varsigma$, and integer $O_0,O_1$ of norm at most $\varsigma(s+1)$, such that

```math
E_j=BR_j+K_j^{\top}\otimes G,\qquad S_{\mathrm{root}}=M_0O_0=M_1O_1,\qquad c=S_{\mathrm{root}}+\sum_j\mathrm{Ev}_j+Br_0.
```

These equations are linear, once the verifier has recomputed each $`\mathrm{Ev}_j`$.

**Lemma (correctness).** Every witness with slack $\varsigma\le 2^{\lambda}$ opens $c$ at every tag, with norm at most $b_1$.

*Proof.* We have

```math
[E_j\mid A_1\cdots A_{j+1}]-(K_j,v,b)^{\top}\otimes G=[BR_j\mid A_1-v_1G\mid\cdots\mid A_{j+1}-bG],
```

so the key equation reads $`M_{vb}(R_jH^K;H^A)=\mathrm{Ev}_j-S_{vb}`$. Adding $`M_{vb}O_b=S_v`$ gives the equation of an edge, and along a path these telescope to $c-Br_0$. Each of the $D-1$ upper edges has norm at most $\varsigma(s+\Gamma)$, and the last has at most $s'+1$. So their sum with $r_0$ has norm at most $s'+\varsigma D(s+\Gamma)\le 2s'$. ∎

**Theorem (ideal openings, in full).** Take $B$ in trapdoor form, and any $A_j$ that are drawn efficiently and independently of the seed. The adversary gets these matrices, $Y$ and the key. It asks for openings at $T$ tags, adaptively and classically. In the ideal game, all parts of the key are uniform, and the opening at $\mu$ is one sample of $`\mathcal{U}_{s'}(M_{\mu};c)`$. The advantage in telling the real game from the ideal one is at most

```math
\mathrm{Id}(T)=\mathrm{PRG}+(D-1)\,\mathrm{PRF}+(8TD+D\kappa w+5)\,2^{-\lambda},
```

where each adversary against the PRF makes $T$ queries. The reductions are straight-line, so the adversary may be quantum, if the PRG and the PRF resist such adversaries too.

*Proof.* Call a node *fresh* if its pads are truly random. At a fresh node we may draw the images $U_0,U_1$ first, and draw $Q_b$ uniformly among the preimages of $U_b$ in its box only when a query first touches the edge $vb$. This changes no distribution.

We move down the tree in games $0$ to $D-1$. In game $j$, the $E_i$ with $`i<j`$ are uniform, and the nodes of depth at most $j$ are fresh. An edge $vb$ into such a node is drawn once, as $`\mathrm{Samp}(S_v+\mathrm{Ev}_{|v|}-S_{vb})`$ at radius $s$, where $|v|$ is the depth of $v$. Everything else is real. Reaching game 0 costs the PRG term.

*From game $j$ to game $j+1$, for $`j<D-1`$.* At a node of depth $j$, the values $Z$ and $S_v$ and the incoming edge depend on the pads only through $U_0$ and $U_1$. Deeper nodes depend only on the PRF keys. So when an outgoing edge is first touched, it is $`W_{vb}=Q_b+\delta`$ with $|\delta|\le\Gamma$, and $Q_b$ is uniform in its coset given everything else. Flooding (ii) and (iii) replace $`W_{vb}`$ by a sample for its target. This costs $(2+4)2^{-\lambda}$ for each of at most $T$ edges.

Now $R_j$ occurs only in $E_j$, which becomes uniform at cost $\kappa w2^{-\lambda}$. After that, $K_j$ occurs only in the PRF calls at the touched nodes of depth $j+1$. The game can be run efficiently given $Y$, so these nodes become fresh at cost $\mathrm{PRF}$.

*The last level.* In game $D-1$, an opening is $`\pi_{\mu}=Q_b+\delta`$, where $Q_b$ is a pad on the last level that serves only this tag, and $|\delta|\le(D-1)(s+w)+1\le D(s+\Gamma)$. Since $`M_{\mu}\pi_{\mu}=c`$, flooding (ii) at radius $s'$ makes the opening ideal, at cost $2\cdot 2^{-\lambda}$ per tag.

No edge is used any longer, and $r_0$ occurs only in $c$, which becomes uniform at cost $2^{-\lambda}$. The root's images are uniform by flooding (i), at cost $2\cdot 2^{-\lambda}$, and hence so is $`S_{\mathrm{root}}=U_0+A_1G^{-1}(U_1-U_0)`$. The statistical costs sum to $`(6T(D-1)+2T+(D-1)\kappa w+3)\,2^{-\lambda}`$. ∎

**Several columns.** One tree can carry $J$ vectors $c$, the key's *columns*. Each node then draws $J$ pairs of pads, and each column has its own $r_0$ and its own last radius, of at least $s'$. The same proof gives independent ideal columns, with the terms $8TD+5$ multiplied by $J$. We call that bound $`\mathrm{Id}_J(T)`$.

We can now state the two facts with which we began.

**Corollary (prediction and uniqueness).** Let the matrices be uniform.

(a) An efficient adversary that asks for openings at $T$ tags outputs $`\pi_{\mu}`$ at an unasked tag $\mu$ with probability at most

```math
\nu(T)=\mathrm{Id}(T+1)+w2^{-\lambda}+q^n/(s')^a.
```

With $`\mathrm{Id}_J`$ in place of $\mathrm{Id}$, the same holds for any nonzero integer combination of the columns' openings.

(b) An adversary that names a tag $`\mu^{*}`$ before it sees the matrices finds two distinct openings of one vector under $`M_{\mu^{*}}`$, each of norm at most $\beta$, with probability at most $\mathrm{SIS}(2\beta)$.

*Proof.* (a) Put $B$ in trapdoor form, and test the guess with one more query. In the ideal game, fix every column but one whose coefficient is nonzero, and use flooding (iv).

(b) Given an SIS instance $`[B\mid A'_1\cdots A'_D]`$, we *plant* it at $`\mu^{*}`$ by putting $`A_j=A'_j+\mu_j^{*}G`$. The matrices are uniform and independent of $`\mu^{*}`$, and $`M_{\mu^{*}}`$ is the instance. Subtract the two openings. ∎

When tags are hashed, a reduction can choose $`\mu^{*}`$ in advance and return it at a guessed query. That is the source of the factors $Q_H$ below.

#### Multi-signatures

When keys add, an attacker can try to choose its key so as to cancel an honest one. Registration prevents that, by making it prove that it can open its own key.

**Theorem (registered multi-signature).** The verifier takes distinct keys $c_i$, each with a registration proof of the root relation at slack at most $2^{\lambda}$. It also takes integer weights $t_i\ne 0$ with $\sum|t_i|\le k$, a message with tag $\mu$, and an aggregate $\sigma$. It accepts if

```math
M_{\mu}\sigma=\sum t_ic_i\qquad\text{and}\qquad|\sigma|\le b_1\sum|t_i|.
```

(a) Let an adversary have a signing oracle for an honest key $c_1$. The probability that it is accepted on a list that holds $c_1$ and on an unsigned message is at most

```math
Q_H\,\mathrm{SIS}(2kb_1)+\nu(T)+\mathrm{col}+\varepsilon_{pf}.
```

(b) Add or subtract two accepted aggregates on one message, doing the same to their weights and dropping any that become zero. If the total weight is at most $k$, the result is accepted, except with probability $`Q_H\,\mathrm{SIS}(2kb_1)+\varepsilon_{pf}`$. Except with the same probability, two accepted aggregates for the same list, weights and message are equal.

*Proof.* (a) Simulate the honest key's proof, and fix one extracted witness for each other key. We charge both steps in the real game. Every key now has an opening $\pi_i$ at the forged tag $`\mu^{*}`$, so

```math
z=\sigma-\sum t_i\pi_i
```

satisfies $`M_{\mu^{*}}z=0`$ and $|z|\le 2kb_1$.

If $z\ne 0$, we solve SIS. The reduction draws $`\mu^{*}`$, plants its instance there, returns $`\mu^{*}`$ at a uniformly chosen query to $H_1$, and runs the signer with a real seed. The adversary's view is unchanged, so the guess is right with probability $1/Q_H$. If $z=0$, then $`(\sigma-\sum_{i>1}t_i\pi_i)/t_1=\pi_1`$. Unless two tags collide, $`\mu^{*}`$ is unasked, so this is a prediction.

(b) Outside the case $z\ne 0$, both aggregates are weighted sums of the same openings $\pi_i$. ∎

So aggregates can be merged in any order, up to total weight $k$. The lists may even overlap: a key of weight 1 in both gets weight 2 in the sum, which the verifier sees.

With BLS, [Ristenpart and Yilek](https://eprint.iacr.org/2007/264) show that a signature on one's own key, under a separate hash, is enough for registration. In our scheme it is not. Let $`f(\mu^{*})=-c_1`$, let $f$ be zero elsewhere, and take $c_2=\mathrm{Ev}([A_1\cdots A_D],f)$. By the key equation, the attacker can open $c_2$ at every tag other than $`\mu^{*}`$, and at $`\mu^{*}`$ it can open $c_1+c_2$.

The other usual defense is to hash the list of keys to get the weights, as [Boneh, Drijvers and Neven](https://eprint.iacr.org/2018/483) do for BLS. That does work here, and needs no proof system. But the weights depend on the whole list, so aggregates for two lists do not merge, and we get only *one hop* of aggregation.

**Theorem (unregistered keys, one hop).** A list $L$ has at most $k$ distinct vectors $c_i$, and no proofs. The weights $`t_i\in\{1,\ldots,2^{\lambda}\}`$ come from a second oracle $H_2$. The verifier checks that $`M_{\mu}\sigma=\sum t_ic_i`$ and $|\sigma|\le\beta=k2^{\lambda}b_1$. Let $\varepsilon$ be the probability of a forgery, in the same sense as for registered keys.

(a) *Classical queries.* Let $t=H_2(L,msg)$, and put $\varepsilon'=(\varepsilon-\mathrm{col})/Q_H$. Then

```math
\varepsilon'(\varepsilon'/Q_H-2^{-\lambda})\le\mathrm{SIS}(3\beta)+\nu(2T).
```

(b) *Quantum queries to both oracles, and classical signing queries.* Let $t=H_2(L)$. Let the LWE problem have dimension $n-1$, with $m$ samples and noise at most $\chi$. Put $\beta'=\chi ma\beta$ and $g=(2Q_H+1)^2$, and take $q\ge 2^{2\lambda+3}\beta'$. Then

```math
\varepsilon\le g\,\big(\mathrm{Id}(T)+\mathrm{LWE}+(Dw+2w+4T+1+g)\,2^{-\lambda}\big)+\mathrm{col}_q,
```

where $`\mathrm{col}_q`$ is the probability of finding a collision in $H_1$.

Both parts need a large $\lambda$. In (a) the left side is below $Q_H^{-3}$, so the bound says something only if the right side is too, which calls for about $3\log_2Q_H+\log_2(16TD+D\kappa w)$. In (b) the term $g^22^{-\lambda}$ calls for about $4\log_2Q_H$. At the $\lambda=128$ of Appendix B, (a) says nothing from $Q_H=2^{28}$ on, and (b) from $2^{31}$. In (b), simulating the oracles also adds about $4Q_H^2$ multiplications to the time of each reduction (K6 of [our lemmas on quantum oracles](../quantum-proofs/quantum-oracle-kit.md)).

*Proof of (a).* We rewind the forger and change only the honest key's weight, so that the other keys cancel. Let each query to $H_2$ first query $H_1(msg)$. Draw $`\mu^{*}`$ and an index $`i^{*}`$, and answer query number $`i^{*}`$ to $H_1$ with $`\mu^{*}`$. Call a run good if it forges on that message and $`\mu^{*}`$ is unasked, which has probability at least $\varepsilon'$.

Now apply the general forking lemma of [Bellare and Neven](https://doi.org/10.1145/1180405.1180453) (CCS 2006). The values that it resamples are the weights of $c_1$ in the answers of $H_2$, and all other values are taken from the fixed randomness, by query number. We get two good runs that share $L$, the message, $`\mu^{*}`$ and every weight except $`t_1\ne t'_1`$. Then $`z=\sigma-\sigma'-(t_1-t'_1)\pi_1`$ is in the kernel of $`M_{\mu^{*}}`$, with norm at most $3\beta$. Either it solves the planted instance, or it is zero and $\pi_1$ has been predicted after $2T$ queries. ∎

*Proof of (b).* In place of rewinding, we use LWE to arrange that very few vectors have any short opening under $`M_{\mu^{*}}`$. A sum in which the honest key has a random weight is then unlikely to be one of them.

*Fix the tag.* Join the adversary, the signer and the last call to $H_2$ into one algorithm, which also outputs the tags that were opened. The quantum counterpart of guessing a query is the measure-and-reprogram technique, Theorem 2 of [Don, Fehr and Majenz](https://eprint.iacr.org/2020/282). At a loss of $g$, it replaces the forged tag by a uniform $`\mu^{*}`$ drawn at the start, in the event that the check passes under $`M_{\mu^{*}}`$ and $`\mu^{*}`$ was not opened. This event can be decided efficiently, and it is unchanged if the run stops when $`\mu^{*}`$ is asked. The reductions simulate both oracles by $2Q_H$-wise independent functions.

*Sign without the seed.* Pass to trapdoor form, then to ideal openings, whose distribution depends only on public values, and then back to a uniform $B$. Put $`A_j=BR'_j+\mu_j^{*}G`$ with $`R'_j`$ binary, at cost $Dw2^{-\lambda}$. Any tag $`\mu\ne\mu^{*}`$ now has a block $`BR'_j\pm G`$, which gives each $u$ the preimage $`\pm(-R'_j;I)G^{-1}(u)`$, of norm at most $w$. So flooding (iii) samples the openings efficiently, at cost $4T2^{-\lambda}$.

*Make openings rare.* By LWE, replace the last row of $B$ by $x^{\top}B'+e^{\top}$, where $B'$ holds the other rows. For $y=(-x;1)$, the row $`y^{\top}M_{\mu^{*}}=e^{\top}[I\mid R'_1\cdots R'_D]`$ is short. So acceptance forces

```math
\Big|\sum t_i\,y^{\top}c_i\bmod q\Big|\le\beta'.
```

The value $\gamma=y^{\top}c_1$ is uniform. So except with probability $2^{\lambda}(4\beta'+1)/q\le 2^{-\lambda}$, no $`0<\Delta<2^{\lambda}`$ has $|\Delta\gamma\bmod q|\le 2\beta'$. Then for each list that holds $c_1$, and each choice of the other weights, at most one $t_1$ passes.

What remains is a search through $H_2$ for a target of density $2^{-\lambda}$. That oracle is independent of everything else, and measure-and-reprogram runs the joint algorithm only once, straight-line. So the search bound K2 of [our lemmas on quantum oracles](../quantum-proofs/quantum-oracle-kit.md) applies, with one output and depth at most $Q_H$, and it bounds the event by $g2^{-\lambda}$. ∎

#### Hiding the key

A shielded spend must not show whose key authorized it. So it publishes a rerandomized key $rk$ with a signature under $rk$, and its spend proof ties $rk$ to the true key in zero knowledge. Our keys rerandomize easily, because every $`M_{\mu}`$ begins with the same block $B$. For a binary $r$, put

```math
rk=c+Br,\qquad\sigma'=\pi_{\mu}+(r;0).
```

Then $`M_{\mu}\sigma'=rk`$ at every tag. We say that the tag *covers* $rk$ if $rk$ is part of the hashed message. Barring collisions, that gives each shifted key its own tags. A signer that opens them only for a shift that it drew itself, and never as plain signatures, meets the condition in (b) below that $c$ is opened at $\mu$ nowhere else.

**Theorem (key shift).** Let $\Gamma'\ge 1$.

(a) *Unforgeability.* Let each listed $rk_i$ come with a proof, also counted in $`\varepsilon_{pf}`$, from which we can extract a registered key $c_i$ and a binary $r_i$ with $rk_i=c_i+Br_i$. Let the weights be positive with $\sum t_i\le k$, and let the verifier's norm bound be $(b_1+1)\sum t_i$. A list in which some extracted $c_i$ is the honest key is accepted on an unsigned message with probability at most

```math
Q_H\,\mathrm{SIS}(2k(b_1+1))+\nu(T)+\mathrm{col}+\varepsilon_{pf}.
```

For a single signature, no other key needs to be registered.

(b) *Hiding.* Let $r$ be uniform, let $\mu$ be any efficient function of $rk$ and the observer's view, and let $c$ be opened at $\mu$ nowhere else. Take $B$ in trapdoor form and simulate the proofs. The observer gets the key, $Y$ and $T$ other openings. Then $(rk,\sigma')$ looks like a uniform $rk$ with a sample of $`\mathcal{U}_{s'}(M_{\mu};rk)`$, beside an ideal key. The advantage is at most $\mathrm{Id}(T+1)+3\cdot 2^{-\lambda}$.

*Proof.* (a) Argue as for registered keys, with $z=\sigma-\sum t_i(\pi_i+(r_i;0))$. The honest key may be listed under several shifts, but its total weight is positive, so $z=0$ still predicts its opening.

(b) Pass to ideal openings, fix $r$, and apply flooding (ii). Then $r$ occurs only in $rk$, which it makes uniform. ∎

Part (b) extends to $N_s$ shifts of one key, each with its own uniform $r$ and meeting the condition at its own tag. Pass to ideal openings once and treat the shifts in turn, which gives $\mathrm{Id}(T+N_s)+3N_s2^{-\lambda}$. The same holds for the thresholds below, with $`\mathrm{Id}_2`$, for spends that share a leader. An $r$ derived from the seed (for thresholds, the leader's) adds a PRF term, and needs a new input for each spend.

Three simple attacks on our scheme show why the conditions are there.

- *Weights must be positive.* With weights $1$ and $-1$, the keys $c+Br_1$ and $c+Br_2$ accept $(r_1-r_2;0)$ on every message.
- *The tag must cover the shifted key.* Otherwise anyone who sees a pair $(rk,\sigma')$ can shift it again, to $rk+Br''$ with $\sigma'+(r'';0)$, as far as the norm bound allows. Two shifts at one tag can also be linked, since their signatures agree outside the first $m$ entries.
- *Keys that are summed must be registered.* If hidden keys are summed at weight 1 without it, an attacker who can open $c_2$ takes $c_2-c_1$ as its key.

The shift is not hidden from anyone who knows $r$, nor from a holder of the seed, who can recompute the entries that $r$ leaves alone.

#### Thresholds

Sums and shifts together give threshold signatures in one round, with no dealer and no nonces. Each member has a key of its own. To spend, $t$ of them sign under the shifted sum of their keys, and the spend proof shows that this sum is one that their policy allows. One leak remains, since the size of a sum of $t$ openings tells something about $t$. So one member, the *leader*, adds a much wider opening that floods the rest.

**Theorem (thresholds behind a spend proof).** Let $K$ be the largest threshold. Each key has a narrow column $c$, and a wide column $\hat{c}$ whose last radius is a common parameter $\hat{s}\ge 2^{\lambda}a(Kb_1+1+w)$. A *policy* is a commitment to a threshold $t\le K$ and to $N$ distinct keys, each registered for both columns. The spend proof shows that

```math
rk=\sum_{i\in S}c_i+\hat{c}_l+Br
```

for a set $S$ of $t$ members, a leader $l\in S$ and a binary $r$. The tag covers $rk$. Each member of $S$ answers with $\pi_i$, and the leader also with $`\hat{\pi}_l`$. The signature $\sigma'$ is the sum of these answers and $(r;0)$, and the verifier's norm bound is $3\hat{s}$.

(a) *Unforgeability.* Let corruptions be static, with $N_h$ honest keys in all. A forgery is an accepted spend on a message for which the members of its policy that are corrupt or have answered number fewer than $t$. It has probability at most

```math
Q_H\,\mathrm{SIS}(6\hat{s})+N_h\,\nu(T)+\mathrm{col}+\varepsilon_{pf},
```

plus the binding error of the commitment. Here $\nu$ is taken for two columns, and $`\varepsilon_{pf}`$ also covers the spend proof.

(b) *Hiding.* Let an observer hold every seed but the leader's, and see neither $r$ nor $`\hat{\pi}_l`$. Take $B$ in trapdoor form, and simulate the spend proof and the leader's registration proof. Let the answers be valid, and let the wide column be opened at $\mu$ nowhere else. Then for all $t$, $N$ and $S$, the pair $(rk,\sigma')$ looks like a uniform $rk$ with a sample of $`\mathcal{U}_{\hat{s}}(M_{\mu};rk)`$. The advantage is at most $`\mathrm{Id}_2(T+1)+3\cdot 2^{-\lambda}`$.

*Proof.* (a) Extract $(S,l,r)$. By binding, they refer to the keys in the policy. Subtract those keys' openings and $(r;0)$ from the signature. A nonzero difference solves the planted instance. Otherwise, use the fact that some $i\in S$ is honest and has not answered. We guess its key among the $N_h$, make the other honest keys ourselves, and predict $\pi_i$, or $`\pi_i+\hat{\pi}_i`$ if $i=l$.

(b) The rest of the signature has norm at most $Kb_1+1$, so the ideal $`\hat{\pi}_l`$ hides it, by flooding (ii). Then $r$ occurs only in $rk$. ∎

The set $S$ is fixed before anyone signs, so a member who stays silent forces a new $rk$ and a new proof. The members must keep the opening of their policy as well as their seeds. And if one key is in two policies, its answer can serve for either.

#### Balance among strangers

In Zcash, value commitments add, and a *binding signature* shows that their sum holds a public total ([Chapter 2](../../02-commitments.md)). If it does, then subtracting the total leaves a public key under which the parties can sign.

Our keys allow the same trick. Take a uniform public vector $u$, and commit to a value $v$ as $cv=c+vu$, where $c$ is a fresh key. If the values sum to $V$, then $\sum cv_i-Vu$ is the sum of the keys, and the sum of the openings signs under it. But one opening $\pi_i$ alone would reveal $c_i$, and hence $v_i$. So strangers mask their openings with pairwise secrets that cancel in the sum, and a NIKE lets them agree on these secrets without a further message.

The scheme is as follows. Values are bounded by $V_0$, and a session has at most $K$ members.

1. **Advert.** For a value $v$, a party publishes an *advert*. It derives the advert's seed by a PRF from a master seed, the parameters, $v$ and a nonce. From the same inputs, in separate domains, it derives the randomness for a NIKE key and for a proof. The advert holds $cv$, the other public parts of the key (the $E_j$ and $`S_{\mathrm{root}}`$) and the NIKE public key. It also holds a strongly simulation-extractable proof of three things: that $|v|\le V_0$ with no slack, the root relation for $cv-vu$ at slack at most $2^{\lambda}$, and knowledge of the exact randomness of the NIKE key.

2. **Answer.** A session $ctx$ names the parameters, $k\le K$ adverts with distinct statements, a total $V$ and a message. Its tag is $\mu=H_1(ctx)$. Let $`k_{ij}`$ be the NIKE secret of adverts $i$ and $j$. Having checked all the proofs, member $i$ answers

   ```math
   y_i=\pi_i+\sum_{j\ne i}\mathrm{sgn}(j-i)\,\mathrm{PRF}(k_{ij};ctx,\{i,j\})\pmod{2Kb_1+1}.
   ```

3. **Verify.** The signature $\sigma$ is the sum of the answers, centered around zero. The verifier checks all the proofs, and that $|V|\le KV_0$, $|\sigma|\le kb_1$ and $`M_{\mu}\sigma=\sum cv_i-Vu`$.

**Theorem (balance among strangers).** Let $\Gamma'\ge Kw$, and put $\beta=2K\max(b_1,V_0)$.

(a) *Balance.* Fix one extracted value $v_i$ for each advert. Even if all parties are corrupt, a session with $V\ne\sum v_i$ is accepted with probability at most $`Q_H\,\mathrm{SIS}(\beta)+\varepsilon_{pf}`$.

(b) *Consent.* A session that lists one of $N$ honest adverts, without its answer, is accepted with probability at most $`Q_H\,\mathrm{SIS}(\beta)+N\nu(T)+\mathrm{col}+\varepsilon_{pf}`$, plus the PRF terms of the master seeds.

(c) *Only sums and repeated adverts leak.* Assume that the two sides of the NIKE agree, except with negligible probability, for an honest key against any key whose randomness is known. Assume also that the secrets shared between honest keys are pseudorandom beside such keys. Let corruptions be static, and allow any sessions, repeats and copies of honest parties. Then an efficient simulator produces the adversary's view, including $B$, up to negligible advantage. It is told only which honest adverts are equal, and one number for each session that all of its honest members answered. That number is the sum of their values.

If every advert has its own nonce, then only the sums leak. But the adversary chooses the sessions, and a sum leaks even when $V$ is false. So a party that answers as the only honest member reveals its value, and sums over overlapping sets of adverts can be subtracted to isolate one. Two copies of a party that use the same nonce also reveal whether their values are equal, since their adverts are equal exactly then.

[Gajland et al.](https://eprint.iacr.org/2023/271) build a NIKE from Module-LWE, Swoosh, that stays correct when keys are made with maliciously chosen randomness.

*Proof.* For (a) and (b), the vector $`(\sigma-\sum\pi_i;\,V-\sum v_i)`$ is in the kernel of $`[M_{\mu}\mid u]`$, with norm at most $\beta$. In (a) it is nonzero. In (b), either it is nonzero or the unanswered opening has been predicted, and we guess whose it is.

For (c), replace the derived seeds and randomness by uniform values, drawn once for each distinct advert, and simulate the honest proofs. Compute the secrets shared with corrupt adverts from their extracted randomness. The secrets between honest adverts become uniform, and then so do their masks, one for each session and pair. With the known masks removed, the honest answers in a session are now uniform subject to their sum. So any proper subset of them is uniform, and a repeated session returns the same answers.

It remains to simulate the sum. Take $B$ in trapdoor form and pass to ideal openings, advert by advert, sampling by flooding (iii). Extraction continues to succeed through these steps, since its success can be tested. Now each honest $cv_i$ is uniform, and unless two tags collide, each session has fresh openings. By flooding (ii), $`\mathcal{U}_{s'}(M_{\mu};c_i)`$ is close to $`\mathcal{U}_{s'}(M_{\mu};0)+\rho(c_i)`$, and a single sample can absorb $\sum\rho(c_i)$, whose norm is at most $Kw$. So the distribution of the sum depends only on the number of honest members and on their $\sum cv_i-(\sum v_i)u$, and flooding (iii) samples it. ∎

Only the openings are merged into one. For each advert the verifier still checks a proof and recomputes the $D-1$ values $`\mathrm{Ev}_j`$, and an answer costs about as much as generating a key.

#### A polynomial SIS bound

Two things make the tree's norms superpolynomial. Flooding costs factors of $2^{\lambda}$, and $H$ grows exponentially with the depth of the circuit. If we ask only for unforgeability, we can avoid both. In place of flooding we use rejection sampling: the signer keeps several columns, and releases one whose edges happen to lie well inside their boxes. And we take a PRF in NC1, that is, of logarithmic depth, and evaluate it as a branching program, for which $H$ grows only linearly with the program's length. This step is due to [Brakerski and Vaikuntanathan](https://eprint.iacr.org/2013/541) for homomorphic encryption, and [Gorbunov and Vinayagamurthy](https://eprint.iacr.org/2014/819) apply it to the key equation.

In detail, a key has $J=2\lambda$ columns and no $r_0$. All levels use one radius $s\ge 2Da\Gamma$, with $`2s<q`$, and $b_1=2Ds$. A column *passes* at $\mu$ if each of its edges on that path, other than the last, lies in $\mathrm{Box}(s-\Gamma)$. The signer releases the opening of its first passing column, with the column's index. The verifier takes distinct pairs of a registered key and an index, with nonzero weights and $\sum|t_i|\le k$. Its norm bound is $\varsigma b_1\sum|t_i|$, where $\varsigma$ is the slack of extraction.

**Theorem (polynomial SIS bound).** Let the PRF be in NC1, and put

```math
\xi(T)=\mathrm{PRG}+(D-1)\,\mathrm{PRF}+O(TDJ+D\kappa w)\,2^{-\lambda}.
```

A list that holds a column of the honest key is accepted on an unsigned message with probability at most

```math
Q_H\,\mathrm{SIS}(2\varsigma kb_1)+\xi(T+1)+2(2s)^{-w}+\mathrm{col}+\varepsilon_{pf}.
```

The probability that some hashed tag has no passing column is at most $\xi(Q_H)+Q_H4^{-\lambda}$. If $\varsigma$, $k$ and $\kappa$ are polynomial in $n$, $D$ and $\lambda$, then $q$ and $b_1$ can be too.

*Proof.* We first sharpen the count of points in a coset, since the flooding lemma is too coarse at this radius.

*Counts.* For $`r\in\{s,s-\Gamma\}`$, put $N_r=(2r)^{w+2\lambda}\ge q^{2n}2^{4\lambda}$, and let $n_r^0(u)$ count the solutions of $B_0p=u$ in the box of radius $r$. Since $B_0$ is a universal hash on that box,

```math
\mathbb{E}\sum_u\big(n_r^0(u)/N_r-q^{-n}\big)^2\le 1/N_r.
```

By Markov's inequality, for all but a $2^{-\lambda}$ fraction of the $B_0$, every count is $(1\pm 2^{-\lambda})N_r/q^n$. Summing over the other entries shows that the counts are just as even under every $M_v$.

*One edge.* Write an edge as $Q_b+\delta$, as before. Given $\delta$ and the node's images, every point of $\mathrm{Box}(s-\Gamma)$ in the target coset is $Q_b+\delta$ for exactly one admissible $Q_b$. So a passing edge is exactly uniform on that set, and an edge out of depth $j$ passes with probability $`(1-\Gamma/s)^{a_{j+1}}`$, up to $3\cdot 2^{-\lambda}$. With the trapdoor we can sample the set exactly. Draw $p$ from $\mathrm{Box}(s-\Gamma+w)$, map it as in flooding (iii), and keep the result if it lies in $\mathrm{Box}(s-\Gamma)$. Each such point has $q^n$ preimages, and we succeed at a constant rate.

*Games.* Give the adversary every passing edge on the asked paths, and tell it which edges fail. Now run the games of Theorem (ideal openings, in full), replacing each edge by a random bit of fixed bias and this sampler. Failed edges are never used.

*Prediction.* A witness opens every column with norm at most $\varsigma b_1$, so we can split on $z$ as for registered keys. If $z=0$, the forger has predicted a nonzero combination of the honest columns at an unasked tag. We test only its last $w$ entries, which costs one more PRF call. There, each column's opening is $Z$ plus the last block of $Q_b$, both at the last node. In the last game the columns are independent, and the view depends on that $Q_b$ only through $U_b$. So by the counts, its last block has mass at most $2(2s)^{-w}$ on any point.

*Completeness.* In the last game the edges pass independently, so a column fails with probability at most $`(D-1)a\Gamma/s<1/2`$. A fresh tag is independent of which edges pass, so all $2\lambda$ columns fail there with probability at most $4^{-\lambda}$.

*Size.* For $\log_2q\le n$, the circuit $f_j$ has depth $O(\log_2(nD\lambda))$, with a constant that does not depend on $q$. By [Barrington](https://doi.org/10.1016/0022-0000%2889%2990037-8)'s theorem, each output bit has a branching program of polynomial length $\ell$. We evaluate it backward, starting from the end values 0 and the bit's *gadget column*, the column of $G$ that holds its place value. Let $C_i$ be the block of $C$ that belongs to input bit $i$. A state that reads $x_i$, and whose successors have values $\alpha_0$ and $\alpha_1$, gets the value

```math
\alpha_0+C_iG^{-1}(\alpha_1-\alpha_0).
```

This is the one-bit construction again, and the value differs from $`\alpha_{x_i}`$ by $(C_i-x_iG)G^{-1}(\alpha_1-\alpha_0)$. Adding the results for the $w$ output bits gives the key equation with $|H|\le w\ell$, so we take $\eta=w\ell$. ∎

The index depends on the key, so we claim neither ideal openings nor a hidden shift for this variant. The PRF may also need a stronger assumption of its own. [Banerjee, Peikert and Rosen](https://eprint.iacr.org/2011/401) construct one in NC1 (their Section 5), from Ring-LWE with a subexponential ratio of modulus to noise, which against quantum attackers we take [only below quasi-polynomial time](../../conventions.md#block-sizes).

#### The ladder

The tree's signatures add only on one message, because its matrix depends on the tag. The ladder moves the tag from the matrix into the target. The verifier checks

```math
\mathsf{L}\pi=\mathrm{tg}(pk,\mu),
```

with one matrix $\mathsf{L}$ for all keys and all tags. Then any two signatures add, and so do their targets.

We start again from a tree, with keys $K_j$ and commitments $E_j$, and with pads drawn by the PRF as before. A node $v$ has two pads $Q_0,Q_1$, whose images are now $U_b=BQ_b$. Let $x$ be the bits of both images, and let the node's *digest* $F_v$ be an SIS hash of $x$. A signature must show two things at each step of its path: that $x$ hashes to the node's digest, and that the pad for $U_b$ vouches for the child's digest $`F_{vb}`$.

The second is the key equation again. Let $`f_{vb}(K)`$ compute $`F_{vb}`$ from the randomness $\mathrm{PRF}(K,vb)$. At depth $j$, the edge $W=Q_b+R_jH$ then satisfies

```math
BW=U_b+\mathrm{Ev}(E_j,f_{vb})-F_{vb}.
```

This time the path is wired into the circuit. So $\mathrm{Ev}$ depends on the tag, and the verifier computes it, by evaluating the PRF homomorphically on $E_j$.

The first is the job of a *rung*, a set of columns that takes $x$ to the digest on one block of rows, and to $-U_b$ on the next. It must serve for either $b$. The obvious way is to give each bit of $x$ two columns, one for each $b$, with the same entry in the upper block. But the difference of those columns vanishes there, so the upper block would not bind what is passed down. We therefore make the upper entries differ, by multiplying them by the columns of a random binary matrix. In exchange, pads, images and digests become matrices of $w$ columns, and each appears multiplied by a public vector $u_j$ that depends on the tag.

Here is how a signature adds up for $D=2$. The path goes through the node $v=\mu_1$, and uses the root's image $U$ and that node's image $U'$.

| Rows | Rung 0 | First edge | Rung 1 | Last edge | Sum |
|-|-|-|-|-|-|
| Block 0 | $`F_{\mathrm{root}}u_0`$ | | | | $`F_{\mathrm{root}}u_0`$ |
| Block 1 | $-Uu_1$ | $(U+\mathrm{Ev}-F_v)u_1$ | $F_vu_1$ | | $`\mathrm{Ev}\,u_1`$ |
| Block 2 | | | $-U'u_2$ | $U'u_2$ | $0$ |

The last column is the target, and it depends only on public values.

**The matrix.** In general, $\mathsf{L}$ has blocks $0,\ldots,D$ of $n$ rows each. Blocks $1$ to $D$ each have a copy of $B$, in columns of its own. For $`j<D`$, rung $j$ has $2w^2$ uniform $n\times w$ matrices $A_i^j$, one for each bit of $x$. It also has a uniform $n\times 2w$ matrix $`B'_j`$, from which we take the binary matrix

```math
V^j=[V_0^j\mid V_1^j]=G^{-1}(B'_j).
```

The rung has a column $(i,c)$ for each bit $i$ and each of the $2w$ columns $v_c$ of $V^j$. On block $j$ this column is $A_i^jv_c$. On block $j+1$ it is the negative of bit $i$'s gadget column if that bit belongs to column $c$ of $[U_0\mid U_1]$, and zero otherwise.

**Keys.** Pads lie in $\mathrm{Box}(s)^{m\times w}$, with $s\ge 2^{\lambda}mw(\kappa w\eta+w)$. A node $v$ at depth $j$ has bits $x=G^{-1}(U_0,U_1)$ and digest $F_v=\sum_ix_iA_i^j$. The key is $`pk=(F_{\mathrm{root}},E_0,\ldots,E_{D-2})`$.

The root relation with slack $\varsigma$ asks for bit strings $K_j$, integer $R_j$ and $x$ of norm at most $\varsigma$, and pads $Q_0,Q_1$ of norm at most $\varsigma s$. The $E_j$ must be as in the tree, $x$ must recompose under $G$ to the columns of $[BQ_0\mid BQ_1]$, and $`F_{\mathrm{root}}`$ must be $\sum_ix_iA_i^0$.

**Targets.** A tag picks integer vectors from the bottom up. We fix a unit vector $u_D$, and put $`u_j=V_b^ju_{j+1}`$ with $`b=\mu_{j+1}`$. Write $`\mu|_j`$ for the prefix of $\mu$ of length $j$. The target $\mathrm{tg}(pk,\mu)$ is $`F_{\mathrm{root}}u_0`$ on block 0, then $`\mathrm{Ev}(E_j,f_{\mu|_{j+1}})\,u_{j+1}`$ on each block $`j+1<D`$, and zero on block $D$.

**Openings.** For each $`j<D`$, take the node $`\mu|_j`$, its bits $x$, and $`b=\mu_{j+1}`$. On rung $j$, the opening has $`x_iu_{j+1,c'}`$ at column $(i,bw+c')$, for $1\le c'\le w$, and zero at the other columns. On the copy of $B$ in block $j+1$ it has $`Wu_{j+1}`$, where the edge $W$ is $Q_b+R_jH$, or just $Q_b$ on the last level.

For the ladder, $b_1=2sw^D$. Its SIS instances have $2w^3+m$ columns, and this number takes the place of $a$ in the condition on $q$.

**Lemma (ladder).**

(a) Every witness opens every tag, with norm at most $\varsigma b_1$.

(b) An adversary finds a nonzero $z$ with $\mathsf{L}z=0$ and $|z|\le\beta$ with probability at most $`\mathrm{Ker}(\beta)=(2D+1)\,\mathrm{SIS}(2w\beta)`$.

(c) After $T$ openings, an efficient adversary predicts the opening at an unasked tag with probability at most

```math
\nu_{\mathsf{L}}(T)=\mathrm{PRG}+(D-1)\,\mathrm{PRF}+(6(T+1)D+D\kappa w+w)\,2^{-\lambda}+q^n/s^m.
```

*Proof.* (a) Rung $j$ adds $`\sum_ix_iA_i^jV_b^ju_{j+1}=F_{\mu|_j}u_j`$ to block $j$, and $`-U_bu_{j+1}`$ to block $j+1$. So a block $`j+1<D`$ sums to $`(BR_jH+F_{\mu|_{j+1}})u_{j+1}`$, which is its target by the key equation, and block $D$ sums to zero. The norm follows from $|u_j|\le w^{D-j}$.

(b) Go down the ladder to the first $j$ at which $z$ is nonzero, either in its part $`(z_i)_i`$ on rung $j$, with $z_i\in\mathbb{Z}^{2w}$, or in its part $z_B$ on the copy of $B$ in block $j$. Nothing comes down from rung $j-1$, so block $j$ reads

```math
\sum_iA_i^j(V^jz_i)+Bz_B=0.
```

Either $`((V^jz_i)_i;z_B)`$ is nonzero, and so solves SIS with norm at most $2w\beta$, or else $V^jz_i=0$ for some $z_i\ne 0$, and then $`B'_jz_i=GV^jz_i=0`$. The first can happen at $D+1$ values of $j$, and the second at $D$. For each case, embed the instance in the matrices concerned.

(c) Take $B$ in trapdoor form, and give the adversary all of $x$ and $W$ for each node and edge on an asked path. Run the games of the tree, replacing an edge $vb$ by $`\mathrm{Samp}(U_b+\mathrm{Ev}-F_{vb})`$ under $B$. The bits, the digest and the incoming edge of a node depend on its pads only through $U_0$ and $U_1$, and $|R_jH|\le\kappa w\eta$. So the $w$ columns of an edge cost $6\cdot 2^{-\lambda}$ in all. In game $D-1$, the last block of the unasked opening is one column of an unseen $Q_b$, which is uniform in its coset. Use flooding (iv). ∎

Part (b) holds for all tags at once, so the reduction need not guess the forged tag, and the tags need not come from a random oracle.

**Theorem (ladder signature).** Let tags be collision-resistant hashes of messages. The verifier takes at most $k$ distinct pairs $(pk_i,msg_i)$ with registered keys, and integer weights $t_i\ne 0$ with $\sum|t_i|\le k$. It checks that

```math
\mathsf{L}\sigma=\sum t_i\,\mathrm{tg}(pk_i,\mu_i)\qquad\text{and}\qquad|\sigma|\le\varsigma b_1\sum|t_i|.
```

A list that pairs the honest key with an unsigned message is accepted with probability at most

```math
\mathrm{Ker}(2\varsigma kb_1)+\nu_{\mathsf{L}}(T+k)+\mathrm{CR}+\varepsilon_{pf}.
```

Sums and differences of accepted aggregates, within total weight $k$, are accepted except with probability $`\mathrm{Ker}(2\varsigma kb_1)+\varepsilon_{pf}`$.

*Proof.* Simulate the honest proof, fix one witness for each other key, and put $z=\sigma-\sum t_i\pi_i$. If $z\ne 0$, then a run with a real seed finds a short vector in the kernel of $\mathsf{L}$. If $z=0$, then barring collisions the forged tag is unasked, and occurs only once under the honest key. We ask for that key's other listed tags and solve for the missing opening. Merging is as for the tree. ∎

The ladder gives up privacy. The root's bits are in every signature, so keys can be neither hidden nor shifted. The verifier also reads every key, and evaluates the PRF homomorphically for every pair in the list.

#### One pad, one use

In both of our schemes a pad is derived from the seed, and it may flood only one value. If the same pad were released once with $R_jH$ and once with $R_jH'$, it would cancel in the difference and leave linear equations in the secret $R_j$. The proofs do not cover that. So the seed must bind the parameters and the circuits, and a signer must recompute the $E_j$ or authenticate them. It must also compute $H$ without error, since a fault there would have the same effect. [Groot Bruinderink and Pessl](https://eprint.iacr.org/2018/355) describe such differential fault attacks on deterministic lattice signatures.

#### Barriers to three shortcuts

Could something simpler do? We might give each signer a trapdoor of its own, and combine the signers' shares by public linear maps. We might draw the pads from a random oracle at signing time, and so avoid evaluating a PRF homomorphically. Or we might check signatures on two messages by one equation, with their matrices side by side. The three parts of the next proposition show what stands in the way.

**Proposition (linear verifiers).** Let the verifier accept an integer $\sigma$ if $M\sigma=y$ modulo $q$ and $\Vert\sigma\Vert_2\le\beta$, where $M$ is onto and has width $\omega$. Its *kernel lattice* $`\{z\in\mathbb{Z}^{\omega}:Mz=0\bmod q\}`$ has full rank. Let an honest aggregate be $\sigma=\sum L_is_i$, for shares $s_i$ and real matrices $L_i$. Here $M$, $y$ and the $L_i$ are public functions of the list of keys and the message.

(a) *Spanning shares.* Given the keys, let the honest shares be independent, with $\sigma$ integral and $M\sigma=y$, and let $`\beta^2\ge(1+\delta)\,\mathbb{E}\Vert\sigma\Vert_2^2`$. Let signer $i$ hold a lattice $\Lambda_i$ such that $L_i\Lambda_i$ lies in the kernel lattice. Let it also hold a sampler that returns points of $\Lambda_i$ with any given mean in the span of $\Lambda_i$, and with covariance at most that of $s_i$. If the $L_i\Lambda_i$ of the corrupt signers span $\mathbb{R}^{\omega}$, then they forge with probability at least $\delta/(1+\delta)$.

Suppose instead that every $\Lambda_i$ has full rank, and that anyone can find a point in the coset of $\Lambda_i$ that holds $s_i$. Then a victim at a uniform position among $k$ honestly made keys is forged by the others with probability at least $`(1-\omega/k)\,\delta/(1+\delta)`$.

(b) *Fresh oracle bits.* Let key generation and opening call an oracle, let $`M_{\mu}`$ be fixed by the parameters and $\mu$, and let correctness hold for every oracle. Resample the oracle at all points that key generation did not query. The probability that this changes $`\pi_{\mu}`$ is at most that of finding two openings of one key at $\mu$.

(c) *Two tags.* For the tree's matrices and $\mu\ne\mu'$, anyone can open every target under $`[M_{\mu}\mid M_{\mu'}]`$, with at most $2w$ nonzero entries, each $\pm 1$.

*Proof.* (a) The forgers take a long solution and use their lattices to shorten it. Take any integer $\sigma_0$ with $M\sigma_0=y$. Write $\sigma_0=\sum L_iy_i$ over the corrupt $i$, with $y_i$ in the span of $\Lambda_i$, and sample independent $v_i\in\Lambda_i$ with means $y_i$. Then $\sigma_0-\sum L_iv_i$ solves the equation, has mean zero, and has second moment at most $\mathbb{E}\Vert\sigma\Vert_2^2$. Apply Markov's inequality.

In the second case, take $\sigma_0=\sum L_is_i^0$, for points $s_i^0$ in the cosets. The same argument works if the column space of the victim's $L_i$ lies in the sum of the others' column spaces. Each index for which this fails gives a vector outside the others' sum. These vectors are independent, so at most $\omega$ indices fail.

(b) Simulate both oracles. They give the same key, and both openings are valid.

(c) At a position $j$ where the tags differ, $`(A_j-\mu_jG)-(A_j-\mu'_jG)=\pm G`$. Put $\pm G^{-1}(y)$ on the first of these two blocks, and its negative on the second. ∎

So in the second case of (a), with $\delta$ not negligible, a secure aggregate needs about one entry for each signer. This is a lower bound on its number of entries, and gives no figure in bytes. Our signers lie outside the model, since they have no trapdoors. Spanning is what drives the attack: [Boneh and Freeman](https://eprint.iacr.org/2010/453) show, from SIS, that a few random short vectors in the kernel do not help in finding one outside their span.

Part (b) says that if openings are unique, then oracle values that key generation never saw cannot affect them. [Fiore and Schröder](https://eprint.iacr.org/2010/648) prove a related black-box barrier for verifiable random functions, whose outputs are also unique. Part (c) is a cousin of the public trapdoor in Lemma 4.1 of [Waters, Wee and Wu](https://eprint.iacr.org/2024/1401), and it is why adding across messages takes a second scheme.

### Algebraic batch arguments

The rest of this appendix takes up the four open questions, with fresh symbols for each. The first asks for a lattice version of the batch argument of Waters and Wu.

Take the simplest statement, that each of $x_1,\ldots,x_k$ is a bit. The public string gives vectors $c_j$ and $`c'_j`$, and the prover commits to the values and their complements as $U=\sum x_jc_j$ and $`U'=\sum(1-x_l)c'_l`$. For a bilinear map $T$,

```math
T(U,U')=\sum_{j,l}x_j(1-x_l)\,T(c_j,c'_l).
```

If the values are bits, the diagonal terms vanish. For each of the other terms the string supplies a hint, a short preimage under a matrix $A$. So the prover can add up hints to get a *certificate*, a short $z$ with $Az=T(U,U')$.

To prove soundness, we would like to switch the string, unnoticed, into a *mode* where the $`i`$th diagonal term has no short preimage. In any one string, few slots can be like that. By the pigeonhole principle, all but $n\log_2 q$ of the $`c_i\in\mathbb{Z}_q^n`$ are signed sums of others, and the same signed sum of hints is a preimage of the diagonal term. This does not yet give the mode away, since such sums can be hard to find. We show that linear algebra on the hints does give it away, once $k$ is larger by a further factor: the width of $A$, up to logarithms. So this way of proving soundness needs commitments or certificates that grow with the batch.

#### A planted row stands out

Norms are Euclidean, $`[x]_q`$ is the centered residue, and $\Omega(q)\le\log_2 q$ counts the prime factors of $q$ with multiplicity.

A *hinted string* gives $`c_j\in\mathbb{Z}_q^n`$ and $`c'_j\in\mathbb{Z}_q^{n'}`$ for $j\le k$, a bilinear map $T$ into $`\mathbb{Z}_q^t`$, and a matrix $`A\in\mathbb{Z}_q^{t\times M}`$. Write $`T_{jl}=T(c_j,c'_l)`$. For $j\ne l$, an efficient deterministic algorithm computes from the string a hint $`Z_{jl}\in\mathbb{Z}^M`$ with $`AZ_{jl}=T_{jl}`$ and $`|Z_{jl}|\le\beta`$, where $\beta\ge 1$. The string is drawn in one of $k$ modes, and no efficient test tells two modes apart with advantage above $\varepsilon$.

The usual way to rule out a short preimage is to plant a short vector $e$ in the row space of $A$, as an LWE sample does. We need only its effect on the hints. A *row at* $i$ is a pair $`\sigma\in\mathbb{Z}_q^t`$, $e\in\mathbb{Q}^M$ with a bound $B$, such that

- for $j\ne l$, the value $`F_{jl}=\langle e,Z_{jl}\rangle`$ is an integer congruent to $`\sigma\cdot T_{jl}`$, with $`|F_{jl}|\le B`$;
- on the diagonal, $`|[\sigma\cdot T_{ii}]_q|>\sqrt{k}B`$.

The *rank* of the row is the largest rank of a block $F[P,P']$ with $P$ and $P'$ disjoint.

Here is how a row gives itself away. Attach to each $c_j$ an integer vector $Y_j$, made of a few sums of its hints. If the rank is low, we expect column $i$ of $F$ to be a combination of a few sums of other columns, and then its entries are one linear function of the $Y_j$. Now ask whether $(c_i,Y_i)$ is an integer combination of the other pairs, with coefficients of any size. If it is not, slot $i$ stands out. If it is, our linear function takes a value at $Y_i$ that is congruent to $`\sigma\cdot T_{ii}`$. That value is large while the others are small, so slot $i$ stands out again. The next lemma says that only a few slots can stand out in these ways.

**Lemma (three counts).**

(I) Among subspaces $N_l$ of a space of dimension $M$, at most $M$ indices $i$ have $`\bigcap_{l\ne i}N_l\nsubseteq N_i`$, and at most $M$ have $`N_i\nsubseteq\sum_{l\ne i}N_l`$.

(II) Among elements $`(c_j,Y_j)\in\mathbb{Z}_q^n\times\mathbb{Z}^D`$ with $|Y_j|\le\gamma$, where $\gamma\ge 1$, at most $n\Omega(q)+D(1+\log_2\gamma)$ lie outside the group generated by the others.

(III) Call $i$ *heavy* if some $\theta$ has $\langle\theta,Y_i\rangle\ne 0$ and $`\sum_{j\ne i}\langle\theta,Y_j\rangle^2\le\langle\theta,Y_i\rangle^2`$. At most $2D$ indices are heavy.

All three properties can be decided in polynomial time.

*Proof.* (I) For each such $i$, pick a vector that witnesses the property. It lies outside a subspace that holds all the other witnesses, so the witnesses are independent.

(II) Start from the group generated by the elements that do not have the property, and add the others one by one. Each step enlarges either the subgroup with $Y=0$, which can happen at most $n\Omega(q)$ times, or the projection to $\mathbb{Z}^D$. The projection gains rank at most $D$ times, and when it grows at equal rank its determinant at least halves. That determinant is at least 1, starts at no more than $\gamma^{\mathrm{rank}}$, and grows by a factor of at most $\gamma$ with each new rank. So it halves at most $D\log_2\gamma$ times.

(III) Consider the orthogonal projection onto the space of vectors $`(\langle\theta,Y_j\rangle)_j`$. An index is heavy exactly when its diagonal entry is at least $1/2$, and the trace is at most $D$.

Linear algebra and Hermite normal forms decide the properties. ∎

**Theorem (planted rows).** Suppose that, for every $i$, a string in mode $i$ has a row at $i$ of rank at most $r$ with probability $1-\delta$. Take integers $h,b,a\ge 1$ and $u\ge 0$ with $h+b+u\le k$ and $a\ge 4r$, and put $D=aM$. Then

```math
1-\delta-\varepsilon\le \exp(-a/8)+\frac{br}{h+1}+\frac{M}{b}+\frac{n\Omega(q)+D(3+\log_2(h\beta\sqrt{a}))}{u+1}.
```

In particular, $k=O(n\Omega(q)+(r+1)M\log_2(k\beta))$ if $\delta+\varepsilon\le 1/2$.

*Proof.* We give a test on a string and an index $i$. Draw uniform disjoint sets of slots $H$, $L\ni i$ and $P$, of sizes $h$, $b$ and $u$, and draw $a$ uniform subsets $y$ of $H$. For $j\notin H$ put $`Y_j=(\sum_{l\in y}Z_{jl})_y\in\mathbb{Z}^D`$, which has norm at most $h\beta\sqrt{a}$. Let $V\subseteq\mathbb{Q}^P$ be the space of vectors $`(\langle\theta,Y_j\rangle)_{j\in P}`$, and for $l\in L$ let

```math
N_l=\{e:(\langle e,Z_{jl}\rangle)_{j\in P}\in V\}.
```

The test passes if $i$ has the first property of (I) among these spaces, or has property (II) or (III) within $`P\cup\{i\}`$.

*A uniform index rarely passes.* Fix the string. Given the sets, $i$ is uniform in $L$. Given $H$, its subsets and $`P\cup\{i\}`$, it is uniform in $`P\cup\{i\}`$. So the three counts bound the probability of passing by the last two terms.

*In mode $i$, the index $i$ usually passes.* Fix a row, and let $W$ be the column space of $F[P,H]$. A uniform subset sum of the columns leaves any proper subspace of $W$ with probability at least $1/2$. So by Hoeffding's inequality the $a$ sums span $W$, except with probability $\exp(-a/8)$, and then $W\subseteq V$. For $`l\in L\setminus\{i\}`$, at most $r$ columns of $`F[P,H\cup\{l\}]`$ lie outside the span of the others, so column $l$ is in $W$ except with probability $r/(h+1)$. Outside these events, $e\in N_l$ for all $`l\in L\setminus\{i\}`$.

Suppose that $i$ has neither property (I) nor (II). The first failure gives $e\in N_i$, so the column $f=F[P,i]$ equals $`(\langle\theta,Y_j\rangle)_j`$ for some $\theta$. The second gives integers $x_j$ with $(c_i,Y_i)=\sum x_j(c_j,Y_j)$. Then $v=\langle\theta,Y_i\rangle=\sum x_jf_j$ is an integer congruent to $`\sigma\cdot T(\sum x_jc_j,c'_i)=\sigma\cdot T_{ii}`$. So $|v|>\sqrt{k}B\ge|f|$, and $i$ is heavy.

To compare the two probabilities, move every mode to mode 1 at a cost of $\varepsilon$, and average over $i$. For the last claim take $a=\max(4r,24)$, $b=10M$, $h=10b(r+1)$ and $u=k-h-b$. ∎

#### A sound slot has a row

A scheme need not plant a row on purpose. If $`T_{ii}`$ has no preimage within a generous norm, then lattice duality supplies a row with small entries, and small entries force a low rank.

**Lemma (rank).** A row of rank $r\ge 1$ has $r\log_2(q/(B\sqrt{k}))\le n\log_2 q$.

*Proof.* Since $\sigma\cdot T$ is a bilinear form, a nonsingular $r\times r$ block can be written over the integers as $XY+qE$, where the product has inner dimension $n$. Expand the determinant by rows. Terms with more than $n$ rows from $XY$ vanish, so its absolute value is at least $q^{r-n}$. By Hadamard's bound, it is at most $(B\sqrt{k})^r$. ∎

The determinant step is proved in Lean, for an integer bound $B$. It is `TicketKeepRank.minor_det_bound`, in [the Lean for our stub-batching barriers](../../lean/recursion/stub-batching-barriers/).

For the duality we use three textbook facts. Let $`\Lambda=\{z\in\mathbb{Z}^M:Az=0\}`$, so that $`q\Lambda^{*}`$ is the set of integer vectors congruent to some $A^{\top}\sigma$. Put $\rho_s(x)=e^{-\pi|x|^2/s^2}$, and draw $y$ from $`\Lambda^{*}`$ with weight $`\rho_{1/s}`$.

- (P) By Poisson summation, $\mathbb{E}\cos 2\pi\langle y,z_0\rangle=\rho_s(z_0+\Lambda)/\rho_s(\Lambda)$.
- (B) By [Banaszczyk](https://doi.org/10.1007/BF01445125)'s bound, this ratio is below $2(0.18)^M$ if $z_0+\Lambda$ has no point of norm at most $s\sqrt{M}$. Also $|y|\le\sqrt{M}/s$, except with probability $0.18^M$.
- (S) By the subgaussian tail bound, $`\Pr[\,|\langle y,z\rangle|>\tau|z|/s\,]\le 2e^{-\pi\tau^2}`$.

**Theorem (batch size).** Let $M\ge 3$, $\tau=\sqrt{\ln(8k^2)/\pi}$ and $g\ge 7\tau\sqrt{kM}$. If no integer $z$ has $`Az=T_{ii}`$ and $|z|\le g\beta$, then there is a row at $i$ of rank at most $`0.36\,n\log_2 q`$. If this holds in mode $i$ with probability $1-\delta$ for every $i$, and $\delta+\varepsilon\le 1/2$, then

```math
k=O(n\log_2 q\cdot M\log_2(k\beta)).
```

*Proof.* If $`T_{ii}`$ has no preimage at all, duality gives a $\sigma$ with $A^{\top}\sigma=0$ and $`\sigma\cdot T_{ii}\ne 0`$, and we take $e=0$ and $B=0$. Otherwise let $`Az_0=T_{ii}`$ and $s=g\beta/\sqrt{M}$. By (P) and (B), the mean cosine is below $1/32$. Let $p$ be the probability that $\langle y,z_0\rangle$ is at distance $1/6$ or more from $\mathbb{Z}$. Then $(1-p)/2-p\le 1/32$, so $p>0.3$. By (S), all the $`|\langle y,Z_{jl}\rangle|`$ are at most $\tau\sqrt{M}/g$, except with probability $1/4$.

So some $y$ has both properties. Take $e=qy\equiv A^{\top}\sigma$ and $B=q\tau\sqrt{M}/g$. Then $`\sqrt{k}B\le q/7<q/6\le|[\sigma\cdot T_{ii}]_q|`$, so this is a row. Its rank is at most $n\log_2 q/\log_2 7$ by Lemma (rank), and Theorem (planted rows) gives the bound on $k$. ∎

Nor need a scheme publish hints. If its commitments add and its check is quadratic, we can make hints out of honest proofs.

**Corollary (schemes in the class).** Take an argument for $k$ statements whose string has modes as above. Let $M$ and $g$ be as in Theorem (batch size), let $\delta+\varepsilon\le 1/2$, and suppose the following.

1. A proof for $x_1,\ldots,x_k$ is a commitment $`U\in\mathbb{Z}_q^n`$ and a certificate $z$. It is accepted exactly if $Q(U)=Az$, $`|z|\le\beta^{*}`$, and certain coordinates of $U$ equal $\sum_j\ell_j(x_j)$. Here $Q$ is quadratic, the $\ell_j$ are additive, and $Q$ and $A$ do not depend on the statements.
2. With the prover's randomness fixed, an honest commitment is $\sum_j\lambda_j(\omega_j)$, where $\omega_j$ is the statement and witness in slot $j$. An honest $z$ is efficiently computed, is accepted, and has norm at most $\beta_0$, where $\beta_0\ge 1$.
3. Three true statements with witnesses, $\omega^0,\omega^1,\omega^2$, are known for which $x^1+x^2-x^0$ is a false statement.
4. In mode $i$, no proof with a false $x_i$ is accepted, except for a fraction $\delta$ of strings.
5. The norm check has slack: $`\beta^{*}\ge(3+4g)\beta_0`$.

Then the theorem's bound on $k$ holds, with $\beta=4\beta_0$.

For an example of item 3, take pairs of strings of which at least one is in the range of a length-doubling PRG $G$. Put $x^0=(G(a),G(b))$, $x^1=(r,G(b))$ and $x^2=(G(a),r')$ for uniform $r,r'$. Then $x^1+x^2-x^0=(r,r')$, which is false with overwhelming probability.

*Proof.* Let $U_0$ be the commitment with $\omega^0$ in all slots. Put $c_j=\lambda_j(\omega^1)-\lambda_j(\omega^0)$ and $`c'_j=\lambda_j(\omega^2)-\lambda_j(\omega^0)`$. The second difference

```math
T(c,c')=Q(U_0+c+c')-Q(U_0+c)-Q(U_0+c')+Q(U_0)
```

is bilinear. At $`(c_j,c'_l)`$ with $j\ne l$ all four commitments are honest, so the same second difference of their certificates is a hint $`Z_{jl}`$. Now suppose that $`Az=T_{ii}`$ with $|z|\le g\beta$. Add $z$ to the honest certificates of $U_0+c_i$ and $`U_0+c'_i`$, and subtract that of $U_0$. The result certifies $`U_0+c_i+c'_i`$, which carries the false statement in slot $i$. ∎

The slack matters, since checks on digits, exact ranges and tight norms do not have it. In applying the corollary, $M$ is the width of $A$, even if fewer entries are sent. Any part of a proof that enters a product must be additive over the slots, and counts among the coordinates of $U$.

For concrete sizes, take a 40-bit prime $q$, $\beta=2^{10}$ and $M=4n$, and let $\delta+\varepsilon$ be small. [We compute](../../code/delivery/lattice-building-blocks/batch_thresholds.py) the batch size from which the inequality of Theorem (planted rows) fails. As $n$ goes from 512 to 2,048, it goes from $2^{32}$ to $2^{36}$ at the rank of Theorem (batch size), where the slack $g$ is about $2^{26}$ to $2^{30}$. For a row of rank 1 it goes from $2^{20.4}$ to $2^{22.5}$. Allowing $\delta+\varepsilon=1/2$ raises these thresholds by one to two bits.

The slack puts $g\beta$ at $2^{36}$ or more, while one planted row $e$ rules out preimages only up to norm $q/(2|e|)$, about $2^{33}$ for LWE noise with $|e|\approx\sqrt{M}$. So at these sizes such a row does not give the hypothesis of Theorem (batch size). Theorem (planted rows) covers it directly: with $B=|e|\beta$ it has $\sqrt{k}B\le q/7$, so Lemma (rank) bounds its rank by the same value.

#### One planted secret

The bound so far allows $n\approx M\approx\sqrt{k}$. One might try to get there with Regev encryption. Let the commitments be the $N$ columns of $W=KX$, where row $j$ of $X$ is the witness in slot $j$. In mode $i$, plant a secret $s$ for which $s^{\top}K$ is short, and is a multiple of a public prime $P$ in every slot but $i$. Then $s^{\top}W$ decrypts to row $i$ modulo $P$, provided that it does not wrap around modulo $q$. So the certificate should bound the entries of $s^{\top}W$. We show that if $s$ is the only such secret, and the check is quadratic with slack, then even the weakest bound needs a certificate with about a third as many entries as $X$ itself.

**Theorem (one planted secret).** Let $q$ be an odd prime and $P$ a public prime. The string gives $`K\in\mathbb{Z}_q^{n\times k}`$, a quadratic map $Q$ on $`\mathbb{Z}_q^{n\times N}`$ and a matrix $A$ of width $M$, with modes and $\varepsilon$ as above. A pair $(W,z)$ is accepted if $Az=Q(W)$ and $`|z|\le b^{*}`$. Write $E_c$ for the unit matrix at position $c=(j,t)$. For each $`X\in\{0,\pm E_c,E_c+E_{c'}\}`$, with $c=c'$ allowed, let an efficient algorithm give $z(X)\in\mathbb{Z}^M$ with $Az(X)=Q(KX)$ and $|z(X)|\le b_0$. Let $`b^{*}>b_0`$ and $`B=4qMb_0/(b^{*}-b_0)<q/2`$. Suppose that in mode $i$ the following hold, except with probability $\delta$.

- (U) $K$ is onto, and there is an $s$ for which $`\kappa=[s^{\top}K]_q`$ is congruent modulo $P$ to $\upsilon e_i$, a nonzero multiple of the $`i`$th unit vector. Every $v$ with $`|[v^{\top}K]_q|_{\infty}\le B`$ has $`[v^{\top}K]_q\in\mathbb{Z}\kappa`$.
- (V) Every accepted $W$ has $`|[s^{\top}W]_q|_{\infty}<(q-1)/2`$.

Then $M\ge(1-\delta-\varepsilon)kN/3$.

*Proof.* We show that the check contains at least $N/3$ independent equations on $s^{\top}W$, and that modulo $P$ they show up in slot $i$ of the honest certificates.

*Short forms.* A *short form* is a pair $(\sigma,e)$ with $e\in\mathbb{Z}^M$, $e\equiv A^{\top}\sigma$ and $`|e|\le qM/(b^{*}-b_0)`$. We claim that if $\sigma\cdot\eta=0$ for all short forms, then $\eta=Az'$ with $`|z'|\le b^{*}-b_0`$. The forms with $e=0$ give some preimage $z_0$. At the Gaussian width $`(b^{*}-b_0)/\sqrt{M}`$, the vector $qy$ belongs to a short form except with probability $0.18^M$, and then $\langle y,z_0\rangle\in\mathbb{Z}$. So the mean cosine is at least $1-2(0.18)^M>2(0.18)^M$, and (P) and (B) give the point $z'$.

*Their shape.* Put $`Z_{cc'}=z(E_c+E_{c'})-z(E_c)-z(E_{c'})+z(0)`$ and $J_c=z(E_c)-z(-E_c)$. Fix a short form, and let $\Psi$ be block $(t,t')$ of the polar form of $\sigma\cdot Q$. For $c=(j,t)$ and $c'=(l,t')$, the integer $`\langle e,Z_{cc'}\rangle`$ has size at most $B$, so it equals $`[K_j^{\top}\Psi K_l]_q`$. By (U) it is $a_l\kappa_j$ with $|a_l|\le B$, and $\Psi K_l=a_ls$ because $K$ is onto. Then $\Psi=sw^{\top}$ with $w^{\top}K\equiv a$, and (U) again gives $`a=\omega_{tt'}\kappa`$ and $`w=\omega_{tt'}s`$ for an integer $`\omega_{tt'}`$. Likewise $\langle e,J_c\rangle=\mu_t\kappa_j$. So, with $\varphi=s^{\top}W$,

```math
2\sigma\cdot(Q(W)-Q(0))=\varphi\,\omega\,\varphi^{\top}+\langle\mu,\varphi\rangle.
```

Let $\mathcal{L}$ be the group generated by the integer pairs $(\omega,\mu)$ of all short forms, and let $m$ be its rank.

*Their number.* If $N>3m$, the Chevalley–Warning theorem gives a nonzero $`d\in\mathbb{F}_q^N`$ with $d^{\top}\omega d=\langle\mu,d\rangle=0$ on a basis, and so on all of $\mathcal{L}$. Scale $d$ so that one entry is $(q-1)/2$, take $\xi$ with $\langle s,\xi\rangle=1$, and put $W=\xi d^{\top}$. By our claim, $W$ is accepted with $z(0)+z'$, which contradicts (V). So $m\ge N/3$.

*The test.* Let $V$ be the rational row space of the matrix with columns $`Z_{(j,t),(j,t')}`$ and $`J_{(j,t)}`$, arranged in blocks by $j$. Its integer points, modulo $P$, form a space $\bar{V}$ of dimension at most $M$. The index $i$ passes if the vectors of $\bar{V}$ supported on block $i$ have dimension at least $N/3$, so at most $3M/N$ indices pass.

In mode $i$, the space $V$ holds $`(\kappa_j^2\omega,\kappa_j\mu)_j`$ for every integer point $(\omega,\mu)$ in the rational span of $\mathcal{L}$. These points have dimension $m$ modulo $P$, and their vectors reduce to $(\upsilon^2\omega,\upsilon\mu)$ on block $i$ and to zero elsewhere. So $i$ passes, and we average over $i$ as before. ∎

Condition (U) is what we get by planting one secret in an otherwise uniform matrix, if $k$ is large and the check has enough slack.

**Lemma (when (U) holds).** Let $s\ne 0$, and let $\kappa$ be primitive, with $`|\kappa|_{\infty}<q/2`$ and $\kappa\equiv\upsilon e_i$ modulo $P$. Let $K$ be uniform given $s^{\top}K\equiv\kappa$, and let $`b^{*}/b_0>16M|\kappa|_{\infty}+1`$. Then (U) fails with probability at most $q^n((2B+1)/q)^k$.

*Proof.* For $v$ off the line of $s$, the vector $v^{\top}K$ is uniform, and we take a union bound. For $v$ on the line with $`|[v^{\top}K]_q|_{\infty}\le B`$, the $2\times 2$ minors of that vector with $\kappa$ vanish modulo $q$ and are below $q/2$, so they vanish. The same two cases show that $K$ is onto, and $\upsilon\not\equiv 0$ because $\kappa$ is primitive. ∎

#### Subvector commitments

The three counts also bear on a question of [Wee and Wu](https://eprint.iacr.org/2022/1515). Their lattice vector commitment can open a whole set of positions with one short vector. They point out that a maliciously made commitment can be opened inconsistently on two *different* sets (their Remark 5.12), and they ask for a lattice scheme without this limitation. We show that if the vectors are long enough and the norm bound has slack, such a scheme cannot have both a linear commitment and a linear check.

**Theorem (subvector commitments).** Let the commitment to $x\in\mathbb{Z}^{\ell}$ be $`U=\sum x_jc_j\in\mathbb{Z}_q^n`$. For each set $S$ of positions, let the check be $T_S(U)=y_S(x_S)+A_Sz$ and $`|z|\le\beta^{*}`$, where $T_S$ and $y_S$ are public linear maps and $A_S$ has width $M$. Let an opening $`Z_{jS}`$ of $c_j$ to its unit vector be efficiently computable, with norm at most $\beta$, where $\beta\ge 1$.

Take a uniform $S$ of size $b$ and a uniform $i\in S$, and let $b+u\le\ell$ and $D=(b-1)M$. Then an efficient algorithm outputs a $U$ with openings to 0 on $S$ and to 1 on $`\{i\}`$, of norm at most $(1.5M+\sqrt{u}+1)\beta$, except with probability

```math
\frac{M}{b}+\frac{n\Omega(q)+D(3+\log_2(\beta\sqrt{b}))}{u+1}.
```

So $b=10M$ and $u=O(n\Omega(q)+M^2\log_2(\beta M))$ give a constant probability of success, if $`\beta^{*}`$ admits that norm.

*Proof.* Draw a set $P$ of size $u$ outside $S$. Write $`Z_{jl}`$ for $`Z_{j\{l\}}`$, and put $`Y_j=(Z_{jl})_{l\in S\setminus\{i\}}`$. Let $R_X$ be the space of vectors $`(\langle e,Z_{jX}\rangle)_{j\in P}`$, and let $`I_l=R_S\cap R_{\{l\}}`$. By count (I) inside $R_S$, the space $I_i$ lies in the sum of the other $I_l$, except with probability $M/b$. Each of its vectors is then $`(\langle\theta,Y_j\rangle)_{j\in P}`$ for some $\theta$. Given $`S\setminus\{i\}`$ and $`P\cup\{i\}`$, the index $i$ is uniform in the latter. So, except with the probability in the second term, $i$ is not heavy and $(c_i,Y_i)=\sum x_j(c_j,Y_j)$ for some integers $x_j$.

Now $c_i$ has the honest opening $`Z_{ii}`$ to 1, and a long opening $`w_0=\sum x_jZ_{jS}`$ to 0. We shorten the pair. Put $`z_0=\sum x_jZ_{ji}`$, and let $E$ be the span of the pairs $`(Z_{jS},Z_{ji})`$ for $j\in P$. If $(e,e')\perp E$, then $`f=(\langle e',Z_{ji}\rangle)_j`$ lies in $I_i$. So $f_j=\langle\theta,Y_j\rangle$ for some $\theta$, and

```math
|\langle e',z_0\rangle|=|\langle\theta,Y_i\rangle|\le|f|\le\sqrt{u}\beta|e'|.
```

Thus $(0,z_0)$ is within $\sqrt{u}\beta$ of $E$. Since $(w_0,z_0)\in E$, the pair $`(w_0,Z_{ii})`$ is within $(\sqrt{u}+1)\beta$ of $E$. Write its projection in a basis of at most $2M$ of the spanning pairs, round the coefficients to integers $m_j$, and subtract $`\sum m_j(c_j;Z_{jS},Z_{ji})`$ from $`(c_i;w_0,Z_{ii})`$. Both equations still hold, and the rounding adds at most $\sqrt{2}M\beta$. ∎

The theorem says nothing about checks whose coefficients depend on $U$, or about vectors with fewer than $M^2$ positions.

### Certificates that survive shifts

The second question comes from the *trapdoor resampling* template that opens our page on [growth under rerandomization](../zero-knowledge/lattice-rerandomisation-growth.md). There a certificate is a matrix of short preimages, and a hop shifts the commitment and resamples the columns. Proposition 2 of that page gives conditions under which a statistically unlinkable hop must widen a column, and Lemma 6 shows that the usual trapdoor sampler meets two of them when its Gaussians are wide enough. Whether the template meets them all depends on how it is filled in, so for the template as a whole the widening is expected and not proved.

[By recursion](../systems/ranked-records-ledger.md), LWE gives unlinkable hops at a size that does not grow with their number. For certificates made of short preimages, both a scheme and a lower bound are open once unlinkability need only be computational. Must each hop still widen the columns by a fixed factor, so that $\log_2 q$ grows linearly with the number of hops?

### Compaction without keys

In the third question, each sender uploads once. A public map, with no key, turns the uploads of a group into one shared header $hd$ and one short value $v_i$ for each sender. We look for a *linear* reader, which decodes $v_i-s^{\top}hd$ with its secret $s$. An upload must hide its message and its address from someone who holds all the addresses. The difficulty is that $v_i$ must contain $s^{\top}hd$, and the header depends on uploads that the sender never sees. The flows of this page supply that term afterward, by the sender's finish or the holders' answers.

Two ways around come to mind: let the senders speak in turn, so that later ones stir in randomness of their own, or hide something behind a slow computation. By itself, neither adds privacy against an observer who sees the public state after each sender and can run the slow computation. If the inputs and randomness of the later senders can be sampled efficiently from that state and public data, with their true distribution given all earlier secrets and views, then the observer can play those senders itself, as often as it likes. And a value that takes depth $T$ and work $W$ to compute from one such continuation takes depth $T$ and work $mW$ for $m$ of them, side by side. So a later party helps only if it holds a secret that cannot be sampled in this way, such as one that is tied to an earlier secret or to a published key.

A third way is to put a small program in each upload, which the public map evaluates on the batch. Can such a program save any bytes if it reads the batch only through a random oracle?

### Joint deletion

A shielded ledger's list of notes only grows. It could shrink if owners removed their spent entries, but nobody must learn which entries went. Rerandomizing the list is not enough. If the survivors simply closed up over a gap, each would see from its new position on which side the gap was. The fourth question asks for a way to do this with short messages. We give two results on what a solution must look like.

#### The model

The parameters $pp$ are a public random string. A list $L$ holds $U$ entries, and each entry $x$ has a key, held by its owner. To delete, an owner posts a *first message* with a *tag* for the entry. It makes this from its key and an *anchor*, a prefix of $L$ that holds the entry.

A *view* $v$ is a list together with an unordered set of $M$ valid first messages for distinct entries. The owners may post further messages on $v$, and so may key holders if the scheme has them. The *transcript* is all that is posted. From it, a public map computes a new list with $U'+\sigma$ positions, where $U'=U-M$ counts the *survivors*. Deletion is *exact* if $\sigma=0$.

Correctness, which we call *Keep*, has four clauses.

1. Messages computed as prescribed are valid.
2. Only an entry's owner can delete it.
3. Deleted entries are not found in the new list.
4. Each survivor $i$ computes its new position $\pi(i)$ from its old one, its key and the transcript, and $\pi$ is injective.

They must hold, except with probability $\eta$, over all the views of any efficient adversary. It chooses the lists, the views, and the keys and randomness of corrupt parties. Except in the second clause, it may learn all keys.

In the game *Privacy($t$)*, two honest entries $p_0,p_1$ lie under one anchor, and the aliases X and Y stand for $p_b$ and $`p_{1-b}`$. The adversary adds entries, orders and forks lists, and chooses the keys and randomness of corrupt owners and holders. It can ask for first messages from X, Y and other honest entries. On valid views it can ask for later messages, from honest owners and from one honest holder. Then it guesses $b$.

In any view that is answered, at most $t$ survivors may be *corrupt*, meaning made or keyed by the adversary. Privacy is *strict* if there is no bound on $t$, so that everyone but $p_0$, $p_1$ and one holder may be corrupt. Let $\delta$ bound the gap between $b=0$ and $b=1$, plus $3\eta$. That term covers failures of Keep, so the proofs ignore them.

#### What a solution must do

The first result extends the remark about closing up. For each new position, the public can list the old entries that might have moved there, its *candidates*. If all these lists are short, then strict privacy forces the new list to keep spare positions. In particular, an exact scheme cannot work within small buckets.

**Theorem (candidates).** For each entry $i$ of $L$, let a set $\Gamma(i)$ of new positions be efficiently computed from the transcript. Let $\pi(i)\in\Gamma(i)$ for survivors, and let each new position be in at most $B$ of the sets. For $M,U'\ge 1$, strict privacy gives

```math
\sigma+1\ge\frac{(1-\delta)M}{B}\qquad\text{and}\qquad\frac{\sigma B}{M}+\frac{B(U'+\sigma)}{U^{\prime 2}}\ge 1-2\delta.
```

So exact deletion has $B\ge(1-2\delta)U'$.

*Proof.* The adversary makes all the other entries honestly. It puts $p_0$, $p_1$ and $M-1$ further owners at uniform positions, and deletes X together with those owners. It uses the whole list as the anchor, and asks for later messages in uniform order. Let $C$ be the $\sigma+1$ new positions that none of its own survivors claims. It tests whether $\Gamma(p_0)$ meets $C$.

If $p_0$ survives, the test passes. If $p_0$ is deleted, it is uniform among the $M$ deleted entries given the transcript and $C$, and at most $(\sigma+1)B$ sets meet $C$. That gives the first bound.

For the second, split $C$ into $\sigma$ unowned positions, which account for $\sigma B/M$, and $\pi(p_1)$. Since $p_1$ is a uniform survivor, the probability that $\pi(p_1)\in\Gamma(p_0)$ is at most the mean of $\min(1,|\Gamma(p_0)|/U')$. This value is public, so its mean moves by at most $\delta$ in the world where $p_0$ is a uniform survivor. There $|\Gamma(p_0)|$ has mean at most $B(U'+\sigma)/U'$. ∎

In fact, hiding who was deleted forces an exact scheme to shuffle the honest survivors secretly.

**Lemma (swap).** Let deletion be exact and strict. Let $j,a,b$ be honest entries under one anchor, with $j$ deleted under that anchor. Let $V$ be the transcript, together with the keys and randomness of all other entries and of all holders but one. Then $(V,\pi(a),\pi(b))$ and $(V,\pi(b),\pi(a))$ are $3\delta$-indistinguishable.

*Proof.* Write $[x;y,z]$ for $(V,\pi(y),\pi(z))$ when $x$ is deleted. The other keys leave two new positions unclaimed. A reduction that holds one of the three keys finds its own position, and the second is the one left over. Taking $`\{j,a\}`$, $`\{a,b\}`$ and $`\{b,j\}`$ in turn as the challenge pair,

```math
[j;a,b]\approx[a;j,b]\approx[b;j,a]\approx[j;b,a].
```

Each step costs $\delta$. ∎

A secret shuffle from a short message is a strong tool. Give each of $n$ parties an equal share of the list, and delete one further entry. Each new position then belongs to one party, and the others do not know which. So a short message has held about $U$ *secret leader elections*, the task that [Boneh, Eskandarian, Hanzlik and Greco](https://eprint.iacr.org/2020/025) study.

To state this exactly, let $W_n$ be the distribution in which one uniform party of $n$ gets 1 and the others get 0. A *generator* deals seeds, which the parties expand alone into many samples. We follow Definition 8 of [Couteau et al.](https://eprint.iacr.org/2026/255), and call it secure for a set $T$ of parties if, given the seeds of $T$, the others' outputs are indistinguishable from outputs redrawn from $W_n$ conditioned on those of $T$. Couteau et al. generate secret permutations, and so leaders, for three parties without obfuscation. The theorem says that exact, strict deletion with short messages would give leaders for any constant number, which is weak evidence that such deletion is hard to build.

**Theorem (implication).** Let deletion be exact and strict, with any $M$ and any number of rounds and holders, and let survivors post nothing. Let $k$ bound the bits that one owner and one holder post for a view of a list of $U+M+1$ entries. Let $|pp|$ include the holders' public keys, and the secret keys of all holders but one. For a constant $n$ dividing $U$ and any $R$, there is a generator for $R(U-O(\sqrt{\lambda U}))$ samples of $W_n$. It is secure for all $|T|\le n-2$, with error $`9UR\delta+2n\,\mathrm{PRG}+2R2^{-\lambda}`$, and its seeds have

```math
|pp|+U|x|+R(k+2|x|+O(\sqrt{\lambda U}\log_2 U))+O(\lambda)
```

bits. They are shorter than the output if $k$, $|x|$ and $\lambda\log_2^2U$ are $o(U)$ and $R$ is large.

*Proof.* Party $i$ owns $U/n$ entries of a base list, with keys from its private PRG seed. For each $r\le R$, the dealer appends to the base list two fresh entries $`j_r,j'_r`$ and $M-1$ dummies. It deletes $j_r$ and the dummies, with the whole list as the anchor. A public seed gives the dummies' keys and randomness, and the randomness of all holders but one.

Independent elections would not give every party exactly $U/n$ wins. So the dealer draws multinomial counts $n_1,\ldots,n_n$ of sum $U-O(\sqrt{\lambda U})$, which are all at most $U/n$ except with probability $2^{-\lambda}$. It *strikes* $`j'_r`$, and $U/n-n_i$ uniform entries of each party $i$. Every seed holds the lists, the posts of $j_r$ and of the remaining holder, and the sorted set of struck positions. Party $i$ outputs the indicator of its own positions among those not struck.

For security, make the keys outside $T$ uniform, and let $H$ be their base entries. Consider the seeds of $T$ before striking, together with all the maps $\pi_r$ on $`H\cup\{j'_r\}`$. Repeat the proof of Lemma (swap) for $`(j_r,a,j'_r)`$ with $a\in H$. Each challenge pair hides at most one base key, whose position in every other view is the one left over. The reduction owns the deleted entries of those views, and asks the honest holder for its posts. So exchanging $\pi_r(a)$ and $`\pi_r(j'_r)`$ costs $3\delta$.

Relabeling is post-processing, and every permutation of $`H\cup\{j'_r\}`$ is a product of at most $3U/2$ such exchanges. So at a cost of $4.5UR\delta$, the $\pi_r$ become independent uniform bijections onto the positions that $T$ does not claim. Now the struck positions outside $T$ are a uniform subset, and the counts outside $T$ are multinomial given their sum. So each remaining position has an independent uniform owner outside $T$, and the two sides of the definition agree. Each side pays these costs once. ∎

A second message may reduce the question for many owners to the question for one. Suppose that a single party, knowing all the positions to be deleted, could do the job with one short message. The owners could play that party together, in the pattern of the two-round multiparty computation of [Mukherjee and Wichs](https://eprint.iacr.org/2015/345): each posts its tag and, under multi-key homomorphic encryption, its position and a PRF key, with a simulation-extractable zero-knowledge proof that the ciphertext is well formed and that the tag and the position are those of its own entry. Anyone evaluates the party's program on the ciphertexts, with the sum of the PRF values at the view as its secret randomness, and the owners decrypt the result by flooded shares, each with a zero-knowledge proof. This is a sketch. All the owners would have to answer, and each would have to check the view and recompute the ciphertext first, since a decryption share of a false ciphertext can give its position away. So the core of the question is this: can lattices give one party a message, much shorter than the list, that deletes the positions it names and meets Keep and Privacy?

## Appendix B. Costs

### Packed delivery

The first table gives the values plotted in the first figure, for full batches of 4,096 slots and with bit packing. An upload comes on top of the wallet's proof and the rest of its transaction.

| Scheme | Messages | Address, kB | Upload, kB | Delivery data, bytes | Argument, bytes per cell |
|-|-|-|-|-|-|
| [Sealed-cell design](../systems/sealed-cell-design.md), three shorter KEMs | 1 | 1.5–1.7 | none | 1,488–1,736 | none |
| Finish-then-sign | 2 | 23.7 | 23.7 | 209 | 73 |
| Sign-then-finish | 2 | 23.7 | 23.7 and a signature | 165 | 74 |
| [Ticket KEM](ticket-kem.md) | 3 | 520–2,070 | 570–2,130 with downloads | 137–167 | in the wallet proof |

**Delivery data.** [The 209 bytes](../../code/delivery/lattice-building-blocks/sizes.py) of finish-then-sign are 72 for the share of $U$, 40 for the finish, 77 for the 20 linear forms, 4 for a pointer to the slot and 16 for the masked diversifier. Sign-then-finish gives readers only five forms, in 19 bytes, and adds a 16-byte tag. With a 2-byte pointer that makes 165. Its readers skip the five early forms, the digest $dc$ and the finish key, which come to 83 bytes.

A cell has 791 bytes besides its ciphertext, of which a scanning wallet reads 264 (Appendix G of [the sealed-cell design](../systems/sealed-cell-design.md)). At 100 payments per second, a block has 7,500 cells in a batch of 8,192 slots, and [a whole cell](../../code/delivery/lattice-building-blocks/costs.py) comes to 1,061 bytes in finish-then-sign and 1,092 in sign-then-finish, against 2,407. In sign-then-finish, each 1% of hosts that fail to finish adds 15 bytes to the average. At 4,096 slots a scan's download falls by a factor of 3.4 or 3.7 from ML-KEM-1024, and of 2.6 or 2.8 from ML-KEM-768.

**The holders' flow.** Once the ordinary ciphertext has been dropped, [we compute](../../code/delivery/lattice-building-blocks/holders.py) 173 bytes of delivery data, before the packing argument. They are 64 for the share of $U$, 40 for $y$, 19 for the fingerprint, 16 for the masked diversifier, 32 for $dg$ and 2 for a pointer. An upload has seven ring elements, or 55 kB, and three boxes.

**The argument and the work.** The second table is [measured](../../code/delivery/lattice-building-blocks/prototype/bench.out) on one core of an Intel Xeon 8375C, with batches full of real payments, half of them to the reader. Each pair is for finish-then-sign and sign-then-finish.

| Slots | 1,024 | 4,096 | 8,192 |
|-|-|-|-|
| Argument, kB | 260; 260 | 299; 302 | 353; 349 |
| The same, bytes per cell | 254; 254 | 73; 74 | 43; 43 |
| Packing and proving, ms per slot | 1.28; 1.16 | 0.85; 0.80 | 0.77; 0.78 |
| Verifying, ms | 5; 5 | 8; 8 | 12; 12 |
| The host's finish, ms | 6; 2 | 9; 2 | 15; 2 |
| The host's download, kB | 413; 509 | 909; 509 | 1,572; 509 |
| Reading, µs per cell | 61; 53 | 53; 49 | 52; 49 |

In finish-then-sign the host downloads and verifies the whole record, and in sign-then-finish it repacks 64 slots. A ticket takes under 0.1 ms to make. Reading covers the argument, decoding under eight keys, and the key-free check on every cell, which is most of the time. It is not far below the time to try an ordinary ciphertext (Section D.3 of [the sealed-cell design](../systems/sealed-cell-design.md)), so packing mainly saves bytes.

The times leave out the finish signature of sign-then-finish, one for each cell. With [our stateless hash-based signer](../signing/stateless-hash-signer.md), the host makes about $2^{17.2}$ hash calls to sign, and the block proof makes 1,348 to verify, beside about 2,800 per payment on the first level of merging in [the sealed-cell design](../systems/sealed-cell-design.md).

### The clue

The argument and the times are [measured](../../code/delivery/lattice-building-blocks/prototype/bench.out) as above. The other rows are [computed](../../code/delivery/lattice-building-blocks/costs.py) for one key at 100 payments per second, with 7,500 cells and one batch of 8,192 slots in each block. The slot map is a bitmap over the slots of the last four batches. For the PIR, we run a two-server scheme on each of the three pairs of servers, with the keys of [Boyle, Gilboa and Ishai](https://eprint.iacr.org/2018/707). Each row carries a Merkle path to its block header. The wallet keeps only an answer that checks at the position that it asked for, and does not react to one that fails. With at most one bad server, the honest pair always gives one that checks. A window has 485 rows at one sync per day, or 290 at three, with $\sigma_w=0.52$ or $0.88$. Each row is fetched for 16 kB.

| | One color | Two colors | Four colors |
|-|-|-|-|
| Clue, bytes per cell | 6.98 | 4.74 | 3.62 |
| The stream, with empty slots and the slot map | 7.9 | 5.5 | 4.3 |
| Address, kB | 31 | 94 | 221 |
| Upload, kB | 32 | 63 | 95 |
| Argument at 4,096 slots, with the elements $B_0$, kB | 326 | 369 | 404 |
| Packing and proving, ms per slot | 1.2 | 1.7 | 2.1 |
| Verifying, ms | 32 | 40 | 36 |
| Stream, MB per day | 68.6 | 47.4 | 36.9 |
| Total with one sync, MB per day | 80 | 59 | 49 |
| Total with three syncs, MB per day | 87 | 66 | 55 |
| Restoring a year of history, GB | 29 | 22 | 18 |
| Growth of the chain, bytes per cell; after pruning | 166; 69 | 174; 66 | 183; 65 |

The totals add 7.9 or 14.2 MB of fetches, and 3.9 MB of headers and carriers. Pruning keeps what readers and Check need: the stream, the check values, the products and the tag commitments. With a full scan, a year's restore takes 5,500 GB or more. The stream grows with the traffic, so at 50,000 payments per second even the clue costs 18–34 GB per day.

The table leaves out the servers' work. Each query makes a server pass over the rows of all the window's cells, which come to 20 GB for a day, and each server is in two of the pairs. With one query for each fetched row, a server passes over 19 TB per wallet per day at one sync, or 12 TB at three.

### The signatures

[We estimate](../../code/delivery/lattice-building-blocks/signature_sizes.py) the sizes from the radii of Appendix A, with $\lambda=128$ and with tags and PRF keys of 256 bits. The SIS instance is sized for block size 638, [the figure for SIS in ML-DSA-65](../../conventions.md#block-sizes). The PRF is SHAKE256, whose 24 rounds take 144 levels of gates. The rest of a node's circuit is two sums modulo $q$, by carry-save adders. The table gives the sizes for the whole circuit, and also for the PRF alone, as if the sums cost no depth.

| Scheme | Circuit | Depth | Signature or aggregate, bits | Key, bits |
|-|-|-|-|-|
| Tree | whole | 835 | $2^{59}$ | $2^{36}$ |
| Tree | PRF alone | 144 | $2^{51}$ | $2^{31}$ |
| Ladder | whole | 1,008 | $2^{137}$ | $2^{90}$ |
| Ladder | PRF alone | 144 | $2^{124}$ | $2^{83}$ |

For the tree, the column of keys counts $c$ alone. The commitments $E_j$, which a registration also shows, take $2^{88}$ bits, or $2^{77}$ at the smaller depth, and checking a registration recomputes every $`\mathrm{Ev}_j`$, which is about as much work as signing. Signing with the tree takes about $2^{210}$ bit operations, or $2^{181}$ at the smaller depth, against $2^{128}$ hash calls for a collision of tags. Even at these sizes, the statistical term of Theorem (ideal openings) is as large as $2^{-53}$ after $2^{64}$ signatures.

## Appendix C. What wallets give up

The table is our assessment of ten wallet properties, most of them drawn from [the goals](../../goals.md), with all the rules of Appendix A in place. At best a scheme keeps what the sealed-cell design has. Theorem (cost of a second message) suggests why several of the losses come together.

| Property | Finish-then-sign | Sign-then-finish | Holders' flow | Clue |
|-|-|-|-|-|
| [A short static address](../../goals.md#z19), paid with one message | lost | address lost; one message only with a visible full ciphertext | address lost | lost |
| [Unlimited unlinkable addresses](../../goals.md#z4) | eight groups, as with ML-KEM in the sealed-cell design | eight groups | eight groups | lost |
| [Accepting a payment tells an attacker nothing](../../goals.md#r43) | only given the argument | only given the argument | only given the arguments | lost: burned notes buy bits of the key |
| [Validity ignores ciphertexts](../../goals.md#z33) | lost | lost | lost | lost |
| [Transactions have one shape](../../goals.md#r45) | lost | lost: a full ciphertext shows | lost: whether a record lists the cell shows | lost |
| [The form of custody is invisible](../../goals.md#z10) | lost | in part | open | lost |
| [Every payment is found from keys and chain](../../goals.md#z18) | given the argument, but a host can strand it | in part: a host can spoil it | given the arguments, and no reorganization past the dropping of the ciphertext | lost below the minimum value |
| [Key privacy when an address is reused](../../goals.md#z20) | given key-dependent Ring-LWE, for 11 finishes | in part: given key-dependent Ring-LWE, Module-LWE and the KEM | in part: given key-dependent Ring-LWE, Module-LWE, the KEMs and one honest holder | for 14 salts, and the rough number of receipts shows |
| [Reads are independent of secrets](../../goals.md#z24) | open | in part | kept | lost |
| A device can check ciphertexts | in part | in part | lost | in part |

[Mine-then-finish](#mine-then-finish), which has no column, loses at least what sign-then-finish does in keys, acceptance, shape and validity. In both flows the host keeps a session, which is [more than a cache](../../goals.md#r39) of the seed and the chain. Losing one shows on chain, since the cell keeps its full ciphertext. It also costs a fee in sign-then-finish, and can link sends in mine-then-finish.

For wallets at the tip of the chain, full archives and validators, the holders' flow saves nothing and adds bytes. With the fresh-key tree, a slot's color shows on chain, and fetching an address leaks bits to the server that holds it. With the clue, the aggregator can link a sender's network address to its slot and its cell.

## Appendix D. The program

[Our program](../../code/delivery/lattice-building-blocks/prototype/) implements Pack, the batch argument, and the cryptographic cores of finish-then-sign, sign-then-finish and the clue, at the parameters of Appendix A. The cores follow the algorithms as written, with eight address groups in the two flows, the search tree, the Gaussian sampler and up to four colors. They include Rules D1 and D4, and the tests of D5 and D6 that read delivery data. The hashes are laid out as H1, H2 and H4 ask. Notes and addresses are small stand-ins with the same tests, and signatures, ordinary ciphertexts and block hashes are taken as inputs from the ledger. The code does not run in constant time. The scripts behind the other figures are in [the folder above it](../../code/delivery/lattice-building-blocks/).

[Its tests](../../code/delivery/lattice-building-blocks/prototype/test.out) read every honest payment correctly, with decoding errors of the size that the noise analysis predicts. They also plant faults. False witnesses are pushed through provers that cheat at one step of the argument, arguments are altered bit by bit, aggregators send false replies and list a ticket twice, servers send false entries, and senders move a finish toward the edge of decoding. Each is refused. Conversely, [a script](../../code/delivery/lattice-building-blocks/prototype/mutate.py) drops 121 checks of verifiers, hosts and readers, one at a time, and [each time a test fails](../../code/delivery/lattice-building-blocks/prototype/mutate.out). It leaves out the checks by which a host halts on a stop word in the packing, in $P_i+\zeta_i$ or, in the two flows, in $\omega$, since those events are too rare to provoke.
