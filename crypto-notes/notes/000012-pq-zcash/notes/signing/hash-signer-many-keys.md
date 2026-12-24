# Sizing a hash-based signer for a billion keys

A ledger's signatures must resist an attacker who may forge under any one of $N$ keys, after stealing some of the others. The usual proof guesses the victim, and loses a factor $N$. For [our stateless signer](stateless-hash-signer.md), a variant of SPHINCS+, that turns a guarantee of 124 bits for one key into 94 bits for $2^{30}$.

Four more bytes in every hash value would buy those bits back, provided that two other parts also gain 30 bits. For that we enlarge the few-time signature at the bottom of the scheme, and take the pseudorandom function behind the secrets to be as strong as its 256-bit key. But our signatures are verified inside a proof, which grows with their bytes and hash calls. This page shows that only some of the values have to grow.

Take one hash chain $x_3\to x_2\to x_1\to x_0$, of which a signature has revealed $x_1$. Suppose that a forgery contains an input that hashes to $x_1$. If that input differs from $x_2$, it is a second preimage, which is hard to find even for someone who knows $x_2$. So the reduction may know every secret of every key, hand over whichever are stolen, and never guess. If the input is $x_2$ itself, the forger has inverted the hash. To profit from that, the reduction plants a challenge whose preimage it does not know. It can then no longer answer a theft of that key, and has to guess.

Only the second case needs the guess, and we can pay for it by lengthening just the values that might have to stay secret. These *inner* values are the secrets and all of each chain but its end, whether or not a signature reveals them. The *outer* values, which are the chain ends and tree nodes, stay short. So do the signed digests, and hence the number of chains does not grow. The few-time signature and the pseudorandom function still need their extra bits, and we must now also assume that second preimages are no easier to find under $N$ independent public parameters than under one.

We prove this in Section 2, and price it in [the flat design](../systems/flat-ledger-theorems.md), a shielded ledger without recursion in which a wallet uploads one proof per payment. With SLH-DSA-128f that upload is 366 kB, with 20 years of history, on [the ledger's parameter set W](../quantum-proofs/quantum-ledger-reductions-set.md), which fixes one choice for each part of the ledger under a single quantum theorem. Our signer with 16-byte values takes 274 kB and has a classical bound of 94.9 bits at $2^{30}$ keys, when the hash function's properties are given their generic strength. Widening the inner values takes 279 kB and reaches 127.9 bits under the assumption about $N$ parameters. Widening everything takes 292 kB and reaches 126.9 without it. For our two signers with 16-byte outer values, the ledger's bound on theft by a quantum attacker is vacuous, because its reduction makes at least $2^{67}$ queries. With 18 bytes throughout it is no longer vacuous, if we go further and take the hash itself, heuristically, to be a random function.

The flat design also uploads each signature in encrypted form, for the sake of its security proof. Section 3 shows that against classical attackers 896 encrypted bytes can do that job, which brings the upload to 256 kB. This takes the same assumption about $N$ parameters, now also at about $2^{254}$ work on $2^{61}$ of them, and 32-byte values, so the signature itself grows to 38 kB.

## 1. The scheme and the game

The scheme is that of Section 2 of the stateless signer, with its widths left free. It has the shape of SPHINCS+, by [Bernstein et al.](https://eprint.iacr.org/2019/1086) A key is a stack of layers of Merkle trees. Each leaf is a one-time key of $v$ hash chains, and signs the tree below it. The lowest layer signs keys of FORS, a few-time signature in which the message's digest $\Delta$ selects one secret in each of $k$ trees. A key comes from three uniform 32-byte strings. A pseudorandom function $\Lambda$ expands $K_1$ into all secrets and $K_2$ into the randomizer $R$ of each digest. The public parameter $P$ enters every call of the hash $H$, and $\Lambda$ does not take it as an input.

**Widths.** Inner values have $s$ bits, outer values $n$ bits, and the digest $y$ that a one-time key signs $n'$ bits, with $n,n'\le s$. Let $\hat H(P,T,M)$ be the first $s$ bits of $H$ on the address $T$ and the message $M$. It is a collection of functions, one for each length of $M$, and $\mathsf F$ is its member on $s$-bit messages.

A chain has $w$ positions (always 4 in our sets). It starts from an $s$-bit secret $`x_{w-1}`$, and $`x_p=\mathsf F(x_{p+1})`$ for $p\ge1$. Only its end $x_0$ is cut to $n$ bits. FORS secrets have $s$ bits, while FORS leaves and all tree nodes are cut to $n$. We write $\mathsf{Th}$ for $\hat H$ with these cuts. It is one tweakable hash function in the sense of Definition 1 of [Hülsing and Kudinov](https://eprint.iacr.org/2022/346): the address fixes the length and the cut, inputs and outputs are filled with zeros, and any other input goes to an unused tag.

A key's *table* lists, for every address $T$, the honest input $M_T$ and its value $V_T$. The value before cutting is $\hat V_T$.

**Digits.** A one-time key reads digits $a_i$ from $y$, and reveals $`x_{a_i}`$ on chain $i$. The proofs need that any other valid digest asks for a hidden value on some chain (Fact 1 of the stateless signer). There are three kinds of parameter set.

- A *plain* set reads the digits from the root below and appends a checksum. Signing never fails.
- A *searched* set, as in the SPHINCS+C of [Kudinov, Hülsing, Ronen and Yogev](https://eprint.iacr.org/2022/778), hashes the two children of that root with a counter below $2^{24}$, until the digits have a fixed sum. The counter is part of $M$, and $\mathsf{Th}$ is replaced by the stateless signer's $`\mathsf{Th}^*`$, which relabels the counter found as 0.
- A *pooled* set is a searched set with a cheaper circuit. A circuit cannot skip calls, so it would normally spend three on every chain. But if four chains have digits that sum to 6, such as $(2,0,3,1)$, the verifier always takes six steps, and the chains can share six calls in place of twelve.

In the flat design the public key is $vk=(P,\mathrm{root})$, and $R=\Lambda(K_2;\mathrm{root},m)$ and $\Delta=H(P,R,\mathrm{root},m)$. The signing device may take the root from its host, the untrusted computer that drives it, and then checks it before releasing a signature. On a false root it releases nothing, which the games below can simulate from $vk$.

**The game.** $\mathsf{Adv}$ is the probability of winning the many-user forgery game with corruptions, Definition 2 of [Bader et al.](https://eprint.iacr.org/2014/797) The attacker sees $N$ public keys, asks for signatures, and may at any time steal a key's $(K_1,K_2,P)$. It wins with a signature, under a key it has not stolen, on a message which that key has not signed. A message on which signing fails for want of a counter counts as signed. Signing is deterministic, so a cloned device only repeats queries. Keys that the attacker makes count as its own work.

## 2. Many keys

As in Section 2 of the stateless signer, the attacker may have a key's *public* values for free: $P$, the public key, the counters, all outer values and digests $y$, and each chain value $x_p$ with $p\le a_i$. A signature holds only $R$, public values and $k$ FORS secrets, whose leaves it *opens*. We count them as opened even if signing fails. An *edge* is an address where $V_T$ is public and $M_T$ is not: a chain address with $p=a_i$, or an unopened FORS leaf. In a searched set, a key that finds no counter has all digits 0, and the table lists counter 0 for it.

**Lemma (descent).** Let the verifier accept $(m',\sigma')$ under an honest key. A procedure that reads only $m'$, $\sigma'$, public values and the set of opened leaves ends in one of these ways.

- *Top*: $\sigma'$ reaches the public key under another $P$. This cannot happen in the flat design, whose public key contains $P$. Elsewhere the public key is 32 bytes of $H$ at the top node.
- *Inner*: the verifier evaluates $\mathsf{Th}(P,T,M')=V_T$ with $M_T$ public and $M'\ne M_T$. At the address of a searched digest, the two differ outside the counter.
- *Edge*: it evaluates $`\mathsf{Th}(P,T,x^*)=V_T`$ at an edge $T$.
- *Cover*: the digest $\Delta'$ of $(m',\sigma')$ selects only opened leaves.

*Proof.* Suppose that we meet neither Top nor Inner, and go down from the root, which the verifier has checked. An evaluation with value $V_T$ at a node or a leaf has input $M_T$. One of a node's two children is the verifier's own output at that child's address. So we reach the leaf of a one-time key, and find that all $v$ chain ends are the table's.

Let $y'$ be the digest from which the verifier read this key's digits $a'_i$, and $y$ the table's. In most plain sets $y'$ is its output at the root below, and if $y'=y$ we go on from that root. In the other sets $y'$ is its output on a message $M'$, with a counter if the set is searched. If $M'$ is the table's, then so is the verifier's output at the root, the child of the root or the FORS key that $M'$ holds, and we go on from there. In the other cases $y'\ne y$ or no counter was found, and there is a least $i$ with $a'_i>a_i$. For a fixed sum this is Fact 1, or else all $a_i$ are 0 and the sum is positive. With a checksum, if no digit read from $y'$ is larger, then their sum is smaller, so one of its base-4 digits is smaller, and that chain's $a'_i$ is larger (Appendix A).

The verifier's step to position 0 of chain $i$ gives $x_0$. If its step to a position $p<a_i$ gives $x_p$, then its input is the public $`x_{p+1}`$, which is not cut, and is its output at position $`p+1\le a_i<a'_i`$. So its step to position $a_i$ gives $`x_{a_i}`$, which is Edge. Below the last layer, the FORS key and nodes lead in the same way to the table's values at the $k$ selected leaves. Either all are opened, or the first unopened one gives Edge. ∎

We split Edge by the forger's input. If $`x^*\ne M_T`$, the forger has a second preimage, as in Inner, and *Hit* is either of these cases. If $`x^*=M_T`$, it has a hidden value, and we call this *Chain* or *Leaf* according to the address. A subscript $u$ adds that the attacker wins on key $u$, so these events are disjoint, over the cases and over $u$.

We bound them by the standard games for SPHINCS+ (Definitions 2 to 7 and 13 of Hülsing and Kudinov, and Definition 18 of Bernstein et al.), as Section 3 of the stateless signer states them. In four of them a classical first stage obtains targets at distinct addresses from an oracle, and may evaluate any member of the collection at other addresses. A second stage learns $P$. It must then find a second preimage of a target (TCR), invert one (PRE), tell the targets from random strings (UD), or predict whether one has a second preimage (DSPR). ITSR is the game of finding a covered digest, PRF that of telling $\Lambda$ from random, and CR that of finding a collision.

A game's name stands for the largest advantage of the reductions built below. Each runs the attacker once, so the attacker may be quantum, with classical requests for signatures and thefts. Let $`\eta=\sum_u\Pr[\mathsf{Hit}_u]`$.

**Theorem 1 (many keys, two widths).** With all games played on one key, and those marked $\mathsf F$ played on the uncut function, in the collection $\hat H$,

```math
\mathsf{Adv}\le\mathsf{CR}+\eta+N\big(2\,\mathsf{PRF}+\mathsf{ITSR}+(w-2)\mathsf{UD_F}+\mathsf{PRE_F}+\mathsf{DSPR_F}+2\,\mathsf{TCR_F}\big).
```

No game in the bracket involves the short widths $n$ and $n'$. In the flat design the term CR is absent.

*Proof.* For Top, run the game from all the keys. The verifier's last input and the top input of the key differ in $P$ and have the same hash, which gives CR. Hit gives $\eta$. For the other three events fix a key $u$, run the other keys honestly, and stop with no output if $u$ is stolen. The sum over $u$ gives the factor $N$.

*Two PRF hops.* In game $G_1$ the randomizer of each distinct message is uniform, and in $G_2$ all starts of chains and FORS secrets are uniform too. Distinct uses of $\Lambda$ have distinct inputs. The distinguisher for $K_2$ draws $K_1$ and $P$, and tests for Cover, Leaf or Chain. That for $K_1$ takes the secrets from its oracle, which lets it sign and rebuild the table along the forgery, and tests for Leaf or Chain. So the three events have total probability at most

```math
2\,\mathsf{PRF}+\Pr\nolimits_1[\mathsf{Cover}]+\Pr\nolimits_2[\mathsf{Leaf}]+\Pr\nolimits_2[\mathsf{Chain}].
```

*Cover.* The reduction is given $P$, draws $K_1$, and computes the root. It takes $R$ from the ITSR oracle on $(\mathrm{root},m)$, once for each $m$. A leaf is opened exactly when one of these queries selects it, and the forger's pair $(R',(\mathrm{root},m'))$ is new because $m'$ is.

*Leaf.* Two reductions draw all FORS secrets and submit each as a target for $\mathsf F$ at its leaf's address. Their second stage has $P$ and every secret, and runs $G_2$. Let $`A(T,z)`$ be the event of a win on $u$ whose descent ends at the unopened leaf $T$ with $`x^*=z`$. Let $`E^=`$ be the union of these with $z=M_T$, which is Leaf, and $`\hat E^{\ne}`$ the union with $z\ne M_T$ and $\mathsf F(z)=\hat V_T$. The first reduction outputs $(T,z)$, and wins TCR on $`\hat E^{\ne}`$. The second predicts "no second preimage" at $T$ on $`E^=`$, and otherwise predicts that its first target has one, which neither gains nor loses. If $`\mathsf{SP}_T`$ says that $\hat V_T$ has at least two preimages, its advantage is at least $`\Pr[E^=]-2\Pr[E^=,\mathsf{SP}_T]`$.

Fix $T$, $z$, the value $\hat V_T$ and every other draw. While $T$ is unopened, the game and the descent read $M_T$ only through $V_T$, which is cut from $\hat V_T$. So $`A(T,z)`$ is equally likely for every $M_T$ among the preimages of $\hat V_T$. If $z$ is one of two or more preimages, $M_T=z$ is then no likelier than $M_T\ne z$. Summing over all that was fixed,

```math
\Pr[E^=,\mathsf{SP}_T]\le\Pr[\hat E^{\ne}]\le\mathsf{TCR_F},
```

and Leaf costs $`\mathsf{DSPR_F}+2\,\mathsf{TCR_F}`$. It matters that the games use the uncut value. An input that matches only the $n$ bits of $V_T$ is a Hit, and plays no part here.

*Chain.* Let $\hat E$ be the event of a win on $u$ whose descent ends at a chain address $T$ with $`\mathsf F(x^*)=\hat V_T`$. It contains Chain. For $p=w-1,\dots,1$, let game $H_p$ start a chain with digit $a\le w-2$ from a uniform value at position $\max(p,a+1)$, and leave the chains with $a=w-1$ as they are. The digits of a one-time key depend only on the layers below it, so these games are defined from the bottom up. Signing needs no value above $x_a$, and $\hat V_T$ is defined in all of them. The game $`H_{w-1}`$ is $G_2$.

Games $`H_{p+1}`$ and $H_p$ differ only on chains with $a<p$, where $x_p$ is $\mathsf F$ of a uniform value in the first and uniform in the second. Since $p\ge1$, it is not cut. So a first stage can build the table from the bottom up, taking these $x_p$ from the UD oracle at their addresses, and every other value, uncut, from the collection oracle, searches for counters included. It stores the table with every $\hat V_T$. The second stage has $P$, computes the public key and each $\Delta$, signs from the table and decides $\hat E$. There are $w-2$ such hops.

In $H_1$, the input at every chain edge is uniform and is used nowhere else. So the first stage takes each such $\hat V_T$ from the PRE oracle, and on $\hat E$ the value $`x^*`$ is a preimage of a target. Hence Chain costs $`(w-2)\mathsf{UD_F}+\mathsf{PRE_F}`$. ∎

The sets in the recursive design (Section 4) are shaped like [the recursive design's signer](recursive-hash-signer.md). A set's public key is a 32-byte hash whose first $n$ bits hold the table's top value, and the sets also search until $z$ *test bits* of $\Delta$ are zero. Lemma 2′ of the signer page is their descent, and its last step extends to two widths in the same way as above. In Theorem 1, ITSR becomes $`\mathsf{ITSR}^*+\delta`$ (from the Cover step of Theorem A′), with $\delta$ the probability that signing goes beyond an allowance of randomizers. The allowance is 1.59 per message when $z=8$. As on the signer page, we assume that for every $P$ and $m$ the fraction of all randomizers with a passing counter is at least 0.631 (for a random function it is 0.633). It follows that $\delta<2^{-2^{47}}$ at $2^{64}$ messages.

It remains to bound $\eta$ without guessing. Treat the $N$ parameters as one, by setting $`\mathsf{Th}^N((P_u)_u,(u,T),M)=\mathsf{Th}(P_u,T,M)`$, and let $\mathsf{TCR}^N$ be the TCR game for this function, on all lengths of message jointly.

**Lemma 2 (second preimages need no guess).**

- (a) $\eta\le\mathsf{TCR}^N$.
- (b) Let $H$ be a random function, independent of $\Lambda$, and let a classical attacker and the verification of its forgery evaluate it $\xi$ times. Then the reduction in (a) wins with probability at most $\xi2^{-\min(n,n')}+N^2/(2\vert\mathcal P\vert)$, where $\mathcal P$ is the set of parameters. If the attacker also makes $q$ quantum queries, $(2q+\sqrt\xi)^2$ takes the place of $\xi$.

*Proof.* (a) The first stage draws every $K_1$, which gives all secrets without $P$. It asks the oracle for every table from the bottom up. Each message is a secret or is made of earlier answers, and the addresses $(u,T)$ are distinct. At a searched digest it asks $(M,0)$, and $`\mathsf{Th}^*`$ answers $V_T$. No digit is needed to build a table. The second stage receives every $P_u$, draws every $K_2$, and runs the real game. It knows all keys, so it answers every theft. On $`\mathsf{Hit}_u`$ it outputs $(u,T)$ and the forger's input, which at a searched digest is relabeled to $`(M',\tau_{M'}(c'))`$ with $M'\ne M$, as in Theorem A of the stateless signer. The events $`\mathsf{Hit}_u`$ are disjoint, so it wins with probability $\eta$.

(b) Two parameters agree with probability at most $N^2/(2\vert\mathcal P\vert)$. If none do, draw $H$ first at the tables' inputs, from the bottom up, with every counter at a searched digest. It is still uniform elsewhere, and the game's own evaluations are at those inputs or at digests $\Delta$. An evaluation at any other input names at most one key and address of a table, and meets that $V_T$ with probability $2^{-n}$, $2^{-n'}$ or $2^{-s}$. A Hit is such an evaluation. For quantum queries, mark each such input with that probability, as in world 2 of Theorem B of the stateless signer, and pass to a world that answers all of them outside their targets. That world never reads the marks and has no Hit, and the game's own evaluations are never marked. So the hidden-set lemma (Lemma 3 there), with $\lambda=2^{-\min(n,n')}$, gives the bound. ∎

One-key TCR implies $\mathsf{TCR}^N$ only with the loss $N$ again. For a random $H$, part (b) has no such loss. A first stage that also evaluates $H$ itself can guess a parameter, and our figures add $N\xi/\vert\mathcal P\vert$ for that.

### Keys that come from seeds

A wallet derives its keys from a seed, and a thief takes the seed. But the reduction of Lemma 2 was handed $P$ by its challenger, and knows no seed that leads to it. We get around this by modeling the derivation as a random oracle $G$, which the reduction programs at the moment of theft. From here on $T$ counts the attacker's queries or time, and $pid$ is the ledger's identifier.

**Lemma 3 (derived keys).** Take $U$ uniform 32-byte seeds, independent of each other and of $G$ and $H$. Let an account's $(K_1,K_2,P)$ be $G(\mathrm{seed},\mathrm{role},pid,\mathrm{label})$, for a random $G$ and a fixed role. The attacker opens $N$ accounts under labels of its choice, may see values of $G$ under any seed at other roles, and may reveal a seed at any time. All these requests are classical. It wins by forging for an account whose seed it has not revealed. With $T$ classical queries to $G$, it wins with probability at most $\mathsf{Adv}+UT2^{-256}+U^22^{-257}$. If the queries are quantum, the bound is $`(\sqrt{\mathsf{Adv}}+T\sqrt U\,2^{-127})^2+U^22^{-257}`$. Here $\mathsf{Adv}$ is for a forger on $N$ keys that runs the attacker once, and calls a random function of its own in place of $G$, once for each query or request. The reductions above pass such a function on to their second stages.

*Proof.* Draw the seeds, a random function $G_0$, and for each seed $i$ a random function $G_i$ of role, identifier and label. The game answers every request about seed $i$ from $G_i$. In world 0 the attacker's oracle is $G_i$ on the inputs that start with seed $i$, and $G_0$ elsewhere. This is the real game unless two seeds agree, which has probability at most $U^22^{-257}$. In world 1 the oracle is $G_i$ on those inputs only once seed $i$ is revealed.

The two oracles agree outside the set of inputs that start with an unrevealed seed. World 1 reads no seed before revealing it, so a query lies in that set with probability at most $\lambda=U2^{-256}$, whatever came before. The hidden-set lemma (Lemma 3 of the stateless signer) then bounds the probability $p_0$ of a win in world 0 by $p_1+T\lambda$ for classical queries, and $`\sqrt{p_0}`$ by $`\sqrt{p_1}+2T\sqrt\lambda`$ for quantum ones.

In world 1, only the game reads $G_i$ until seed $i$ is revealed, at points that the classical requests name. So the value at an account can be drawn when it is first opened, and the forger takes the next key of its game for it. It draws the seeds itself, and takes $G_0$ and all other values of the $G_i$ from its own random function, on disjoint inputs. When seed $i$ is revealed, it steals the keys of that seed's accounts, and from then on answers with them at their points. Accounts opened later on that seed read their keys from $G_i$, and use no key of the game. This is world 1 exactly, and a win there is a forgery under an unstolen key, so $p_1\le\mathsf{Adv}$. ∎

The first two steps use nothing about forgery. They hold for any event of the keys, the requests and the attacker's output, with the probability of that event in world 1 in place of $\mathsf{Adv}$.

The forger's random function has a cost. For classical queries a table supplies it. For quantum ones, [a machine with quantum-addressable dictionaries](../quantum-proofs/quantum-ledger-reductions.md#time) runs it as a compressed oracle, and looks each query up among the revealed seeds and stolen keys, in about the attacker's time. On plain circuits the time is about squared, since a function of bounded independence takes about $4q^2$ multiplications to answer $q$ queries and requests ([K6 of the toolkit](../quantum-proofs/quantum-oracle-kit.md#k6-reductions)), and each lookup is a scan. The games of Theorem 1 are played at the forger's time. The proposition below counts only queries to $H$ and $\Lambda$, so this cost does not enter it.

Every opened label counts in $N$. The identifier $pid$ must bind the scheme's name and parameters, since two sets under one $pid$ would share their secrets.

In the flat design $G$ is already an oracle that no circuit computes. The recursive design derives keys with [keyed BLAKE3](../systems/hash-modes.md), which its circuits do compute, so programming it $N$ times is a heuristic there, and each earlier step of derivation adds $N\cdot\mathsf{PRF}$. Deriving with a function that no circuit computes avoids the heuristic. So does the setup value in Lemma 8(b) of the stateless signer, for accounts fixed in advance.

### A random hash

If the hash itself is a random function, no victim is guessed at all. Theorem B of the stateless signer carries over to two widths and to plain sets. Let $f_u$ be the share of digests that $Q_u$ uniform digests cover, where $Q_u$, fixed in advance, bounds the messages that key $u$ signs. As there, the attacker makes $q$ quantum queries and $c$ classical evaluations, which include those that verify its forgery. They omit those that repeat the verifier's work on an honest signature, with its own key and message. In the flat sets $H$ and $\Lambda$ are one hash on inputs of different types (Appendix A), so for a random hash they are independent.

**Proposition (random hash).** In the flat design, let $H$ and $\Lambda$ be independent random functions, and put

```math
\varepsilon_1=N2^{-256},\qquad\varepsilon_2=\mathbb E\max\big(2^{-n}+2^{-s},\ 2^{-n'},\ \max_uf_u\big),\qquad\varphi=3N^22^{-257}.
```

Then $`\sqrt{\mathsf{Adv}}\le2q(\sqrt{\varepsilon_1}+\sqrt{\varepsilon_2})+\sqrt{c(\varepsilon_1+\varepsilon_2)+\varphi}`$. For the sets of the recursive design, with 192-bit randomizers, Theorem B′ holds with $`\varepsilon_2=\mathbb E\max(2^{-n}+2^{-s},2^{-n'},N2^{-256},2^{-z}\max_uf_u)`$.

*Proof.* Follow the three worlds in the proof of Theorem B. There are no seeds, so world 0 draws the triples $(K_1,K_2,P)$, an output for each honest point of $\Lambda$, and whole outputs of $H$ at the tables' inputs. At a searched digest these include every counter, and those points are always released. It is the real game unless two keys share a $K_1$, a $K_2$ or a $P$, which gives $\varphi$. World 1 hides the points of $\Lambda$ under unstolen keys, and the honest inputs $(P_u,R,\mathrm{root},m)$ of digests that have not been signed. A point of $\Lambda$ is hidden only if its key is one of $N$, and an input of a digest names $u$ and $m$, and must hold one 256-bit $R$. That gives $\varepsilon_1$.

In world 2, the target set of an input at an address with public $V_T$ holds the outputs whose cut is $V_T$, and that of a digest holds the covered ones. Which values are public depends on the digits, and these are read from public values: from searched digests, or in a plain set from roots and FORS keys. The hidden values are the FORS secrets and the chain values above $`x_{a_i}`$. Each is an independent uniform $s$-bit draw, which world 2 does not read before its release. So an input at an edge is marked with probability at most $2^{-n}$ and holds the secret with probability $2^{-s}$. Above an edge it can only hold a hidden value, and at the other addresses it can only be marked. That gives $\varepsilon_2$. By the descent, a forgery needs an evaluation at a marked or hidden point, and the proof ends as there. In the proof of Theorem B′ the same change is made in world 2. Worlds 0 and 1 there read only the widths of seeds, subkeys, $P$, the public key and the randomizers, which stay as they are. ∎

### What the bounds are worth

We take $N=2^{30}$ keys and up to $2^{64}$ messages under each. On this page "$`b`$ bits" means that a bound reaches 1 at work $2^b$, unless we name another probability, and bits are rounded down. There are three ways to get a figure, from the weakest assumption to the strongest.

The first two give each game in Theorem 1 its classical value for a random function, as in Section 5 of the stateless signer. The proof of its Fact 2 gives these values for reductions of this kind, up to a term $\xi2^{-192}$ in ITSR for meeting a 32-byte randomizer before it is drawn, with the bound of [note 000011](../../../000011-bitcoin-upgrade/appendices/h-second-preimages.md) for DSPR. At work $\xi$, the games on $\mathsf F$ sum to $(w+3)\xi2^{-s}$, with PRE counted twice. ITSR is $\xi2^{-z}X$, where $X$ is the probability that a random digest is covered. For the flat sets PRF is $\xi2^{-256}$, from the length of the key, where the stateless signer uses BLAKE3's 128-bit target. Wider values shrink neither PRF nor ITSR, so the wider sets below also have more FORS trees, which lower $X$. The column *one-key games* charges $N$ times the one-key TCR for $\eta$. The column *N parameters* assumes that $\mathsf{TCR}^N$ also has its random-function value. We take the constant in TCR to be 1, and 2 would cost up to one bit.

The third takes the hash itself to be a *random function*. The proposition then bounds $\mathsf{Adv}$ by about $\xi(\varepsilon_1+\varepsilon_2)$, or by about $4q^2\varepsilon_2$ for $q$ quantum queries, and Lemma 4 of the stateless signer bounds the mean of the largest $f_u$.

[We compute](../../code/signing/hash-signer-many-keys/counts/levels.py) these bits for the flat design's sets. R13 is pooled, A18 is searched, and the others are plain.

| Set | Outer, inner bytes | FORS trees | One-key games | $N$ parameters | Random function | The same, quantum, at 1/2 |
|-|-|-|-|-|-|-|
| S0, R13 | 16, 16 | 22 | 94.9 | 95.1 | 126.9 | 61.9 |
| P0 | 16, 21 | 28 | 97.9 | 127.9 | 127.9 | 62.4 |
| S18, A18 | 18, 18 | 25 | 110.9 | 111.1 | 142.9 | 69.9 |
| All 20 | 20, 20 | 28 | 126.9 | 127.1 | 158.9 | 77.9 |

So the set to choose for about 127 bits depends on what one is willing to assume. One-key games ask for 20 bytes throughout, the $N$-parameter assumption for P0, and a random function only for S0.

The one-key and $N$-parameter columns leave out the reductions' first stages. These build the keys' tables in [up to $2^{109}$ queries](../../code/signing/hash-signer-many-keys/counts/levels.out), and one on $\mathsf F$ stores up to $2^{84}$ bytes for its second stage. The columns do count honest signing as work, so an entry of $b$ bits is vacuous beyond $2^{b-16.8}$ signatures in all. Thus 95 bits allow $2^{78}$ signatures, and 111 bits run out just at the full load of $2^{94}$. At that load a 127.9-bit bound starts from $2^{-17}$.

Against a quantum attacker these two columns give far less. The generic value of UD for $q$ quantum queries is $12q2^{-s/2}$ (Section 5 of the stateless signer), so its term in Theorem 1 alone is $24Nq2^{-s/2}$. It reaches 1 at 29.4 bits for S0 and R13, 37.4 for S18 and A18, 45.4 for All 20 and 49.4 for P0. Honest calls count in $q$, so even the last is vacuous at $2^{33}$ signatures in all.

Nothing enforces the limit of $2^{64}$ messages, and beyond it the bounds [decay gradually](../../code/signing/hash-signer-many-keys/counts/decay.py). For a random function, S0 and R13 keep 124.4, 115.1, 91.5 and 61.2 bits at $2^{65}$, $2^{66}$, $2^{68}$ and $2^{70}$ messages per key.

The flat sets use the ledger's own hash $h$, which is TurboSHAKE256, the twelve-round Keccak sponge of [Bertoni et al.](https://eprint.iacr.org/2023/342) With an ideal permutation called $\sigma$ times, the classical bound gains a term $\sigma^22^{-509}$, by Theorem 2.2 of [Almeida et al.](https://eprint.iacr.org/2019/1155) For the real permutation, the designers' Claim 1 compares TurboSHAKE with a random oracle, excluding multi-stage games and attacks that rest on its having a short description. If we assume that neither exclusion touches the forgery game, the claim carries the classical random-function figures over to $h$, with the $2^{111}$ calls of $2^{94}$ honest signatures added to the attacker's. This is a wider use of the claim than the flat ledger's own theorems make.

### Putting the signer in the flat ledger

Appendix A gives the byte format of the flat sets. Appendix B writes their verifiers as circuit equations, and proves that the equations can be satisfied exactly when the signature is valid. That the prover's tables of constraints are these equations is an assumption.

**Assumption R (correct circuits).** The tables of the wallet proof are the equations of S1 in [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), changed as in Appendix B. Each equation is alone at its address, in the form of Section 6 of [the flat ledger](../systems/flat-ledger-theorems.md). For the options SE and Z, clause 5 of the relation is read as in Section 3 below.

With the lemma of Appendix B and Lemma R of that supplement, the assumption gives the ledger's hypothesis that its constraints express its relation. Two tests support the assumption. [A model of the equations on words](../../code/signing/hash-signer-many-keys/checks/equations.py) agrees with the verifier for every set. [The prover's tables](../../code/signing/hash-signer-many-keys/checks/circuits.sh) for S0, P0, A18, R13 and R13 with option Z, in [the formats of sets A, U and C](../systems/flat-parameter-set.md) with two inputs and the signer's tag $sg=0$, agree with a checker of the relation on valid and altered witnesses. Outside the signer, the tables of those sets differ in part from the equations of S1.

The signer then fits Section 3 of the flat ledger. It needs no context string, since its keys and $m$ already depend on $pid$. The ledger's theorems bound forgery by a term $U\cdot\mathsf{euf}$, the number of accounts times the probability of forging under one key. The many-key advantage $\mathsf{Adv}$ can take its place. Theorem 1 keeps a factor $U$ only on games that do not involve the short widths, Lemma 2 bounds the remaining term without guessing a key, and Lemma 3 carries the bound over to keys that come from seeds.

**Corollary (the flat ledger).** Take Assumption R and a plain set, and let $\mathsf{Adv}$ be for $U$ keys and a forger of time $T$, which as in the ledger's theorems is the time of the whole run, with all its parties.

- (a) The flat ledger's *safety theorem*, Theorem A, holds with $\mathsf{Adv}$ in place of $U\cdot\mathsf{euf}$.
- (b) Theorems A1 and A2 of [the quantum reductions](../quantum-proofs/quantum-ledger-reductions.md) and Theorem E(b) of [their supplement](../quantum-proofs/quantum-ledger-reductions-set.md) hold with the quantum bound of Lemma 3 in place of the first term of $\varepsilon_u$.
- (c) The flat ledger's privacy theorem, Theorem B, holds with $\mathsf{Adv}$ in place of $U\cdot\mathsf{euf}$.

*Proof.* A plain set always signs, and the verifier accepts what it signs. In each theorem the term bounds the event Forge, which is decided within one run: an account's seed is unrevealed, and the decrypted string is a valid signature under its key on an $m$ that it never signed.

(a) Apply Lemma 3 to the whole run, with one account on each seed. A device reads its signing key only to give $vk$ and to sign, and all else that it derives from its seed has another role. If the other parties make $T'$ queries, then $U+T'\le T$, so $UT'2^{-256}+U^22^{-257}\le T^22^{-257}$, and Forge has probability at most $\mathsf{Adv}+T^22^{-257}$. The proof of Theorem A bounds it by $U\cdot\mathsf{euf}+UT2^{-256}$, and a queried seed enters that proof nowhere else. The rest of its last term, for a repeated $s$ and for running out of nonces, is below $T^22^{-256}$. So with our bound on Forge in place of that one, these terms still sum to less than $2T^22^{-256}$.

(b) The step *Forge* in the proof of Theorem A1 gives the first term of $\varepsilon_u$, and the other two theorems take it from there. Its requests are classical, so Lemma 3 replaces that step.

(c) Theorem B pays for Forge in the last game of its proof. There the accounts' keys are already uniform and independent, none is disclosed, and the game reads a signing key only to give $vk$ and to sign the $m$ of a plan. So a forger can take all $U$ keys from its own game and run the last game exactly, with no theft. ∎

A searched set refuses to sign if it runs out of counters. For a random $h$, the probability that any key of R13 or A18 does so is below $2^{-22000}$, but for a fixed $h$ we have no bound. These sets therefore need the rules of Theorem K4 of the quantum supplement, which allow a signer to refuse and count a refused message as signed, as our game does. In the classical proof, as in those of Theorems A1 and A2, only the argument for freezing uses that every request is answered. So under those rules part (a), and part (b) for Theorems A1 and A2, hold for all events but freezing, and for freezing an answered request with a real input. We call this the *answered form*. The other cases of freezing, and restoring a wallet from its seed, add the terms of Theorem K4(b) and (c) for the probability of a refusal. Privacy for these sets is the sketch after that theorem.

## 3. Encrypting less of the signature

The flat design encrypts signatures for the sake of its security proof. That proof obtains witnesses by rewinding the attacker, with the algorithm Ext of [the extractor's page](../systems/ledger-theorem-no-oracle.md), and rewinding nearly squares the work. For a run of time $T$ with $Q$ oracle queries, Ext has mean time $\bar t=T(2+(\ell+1)Q2^{-b_1})$, where the proof has $\ell$ columns and $b_1$ bits of proof of work in its first round.

We use the ledger's parameter set W, from S13 of the quantum supplement. With ideal oracles and the TurboSHAKE designers' claim for $h$, its classical bound reaches 1/2 at $T=2^{120.2}$ and $2^{-20}$ at $T=2^{106.4}$, where $\bar t$ is $2^{238.4}$ and $2^{210.8}$. A forgery that arrives so late contradicts nothing about a 128-bit signature.

So clause 5 of the ledger's relation has the wallet encrypt its signature under a key $k$, and wrap $k$ under the keys of each note (coin) that it spends. The ciphertext $ct$ is a *port*, a public value of the proof that is uploaded but stays off chain. A theft names the stolen note, so the reduction decrypts a forgery at once, without rewinding.

Here are two ways to upload less. Both lean on Ext, so this section covers classical attackers only. Theorem 2 of the extractor's page, on which the safety theorem rests, pays separately for an event Short of the run and for a *hit* by the extracted witnesses. Its proof allows a hit to be any event of the run and the witnesses, and we use that freedom. In the safety game, call an input *accused* if it is the slot named for theft, or for freezing the first slot that shows a name of one of the named notes. The run fixes at most one such slot, and with it an account, a message $m$ and, by clause 5, a key $`k^*`$. We let the run draw the keys of all $U$ accounts from $G$ before anything else.

### Option SE: encrypt a few sums

Make every chain value and tree node 256 bits long, so that even the extractor is unlikely to find a second preimage of one. A forgery then has to repeat a short digest or contain the table's true secrets. Both must still be caught during the run, since the rewinding reduction has too much time and holds every seed. But one secret is enough, and a reduction that knows all of a layer's chain values except one can recover that one from their XOR. So it suffices to encrypt the XOR.

In detail, take a plain set with $n=s=256$, in which a one-time key signs $y$, 128 bits of $H$ at an address of its own on the root or FORS key $M$ below it. The *hints* of a signature are the randomizer $R$, the XOR $\sigma_F$ of its FORS secrets, and for each layer $l$ the message $M_l$ that the verifier computes and the XOR $\sigma_l$ of the $v$ chain values. With 13 layers that is 28 values, or 896 bytes. Clause 5 encrypts the hints in place of the signature.

Decrypt $ct$ under $`k^*`$, and compute from its $R$ the digest $\Delta'$, which selects a one-time key in each layer. Find the first layer $l$, from the top, whose $M_l$ is not the table's. Let $y'$ be the digest of $M_l$, with digits $`a'_i`$, and let $y$ be the table's. The event $`\mathsf{Forge}^*`$ says that a slot is accused, the account's seed is unrevealed, it never signed $m$, and one of the following holds.

- (D) $y'=y$.
- (S) $y'\ne y$, and $\sigma_l$ is the XOR of the true chain values at the positions $`a'_i`$.
- ($\mathrm S_F$) There is no such layer, and $\sigma_F$ is the XOR of the true secrets that $\Delta'$ selects.

Let *wide* $\mathsf{TCR}^{N'}$ be the game $\mathsf{TCR}^{N'}$ with no target at the address of a digest $y$, so that every target has 256 bits.

**Theorem 4 (hints suffice).** Take Assumption R, and let $T$ also cover the time to sign once. Suppose that the $L$-step program in the proof wins wide $\mathsf{TCR}^{N'}$, for $N'=U(L2^{-224}+2)$, with probability at most 1/2. Then the safety theorem and the privacy theorem hold for option SE with $f+\sqrt2(\bar t+2^{224})/L$ in place of $U\cdot\mathsf{euf}$, where, with all games at time $T$,

```math
f\le\mathsf{TCR}^U+U\big(2\,\mathsf{PRF}+\mathsf{ITSR}+v((w-2)\mathsf{UD_F}+\mathsf{PRE_F})+\mathsf{DSPR_F}+2\,\mathsf{TCR_F}\big).
```

*Proof.* In the proof of the safety theorem, put $`\mathsf{Forge}^*`$ in the place of Forge in Short. Call it a hit if verifying the signature in the witness for the accused slot, under the accused account's $vk$, evaluates $\mathsf{Th}(P,T,M')=V_T$ with $M'\ne M_T$, at any address $T$ other than that of a digest $y$.

*The events are witnessed.* Only the arguments for theft and freezing read the signature. Take a clean run outside Short, and witnesses with no collision of $h$ and no hit. Suppose that a slot is accused, and that its account is unrevealed and never signed $m$. Step (iv) of that proof shows that the witness has the accused note, and so this $vk$ and $`k=k^*`$. By clauses 4 and 5 its signature is valid, and has the decrypted hints.

Follow the verifier down from the root. With no hit, every evaluation that gives a value of the table, other than a $y$, has the table's input, whether that input is public or not. So in a layer whose root is the table's, the chain ends are the table's, and step by step so are all $v$ chain values of the signature, at the positions that the verifier reads from the digest of its $M_l$. If $M_l$ is the table's, it is the verifier's output at the root below, and we go on. At the first layer where it is not, we have (D) or (S). If there is none, the FORS key, nodes, leaves and secrets are the table's, which is ($\mathrm S_F$). So $`\mathsf{Forge}^*`$ holds, against our assumption. Hence the account signed $m$, and both arguments end as before.

*Hits.* The first stage is that of Lemma 2 on $N'$ keys, without the digests $y$, which no other entry of a table reads. Let $\mathsf{Find}$ take the next $U$ keys, draw their $K_2$, and run Ext with these triples as the run's first answers of $G$. They are uniform and independent, and every replay shares them, so this is Ext exactly. Then $\mathsf{Find}$ verifies the one signature beside the table's values on its path, outputs a hit if there is one, and idles until it has run for $2^{224}$ steps. It succeeds with the probability $\xi$ of a hit, in mean time at most $\bar t+2^{224}$. Repetitions on new keys are independent, which is all that the proof of Lemma 4(ii) of the extractor's page uses. Its $L$-step program starts at most $L2^{-224}+2$ of them, and the lemma gives $\xi\le\sqrt2(\bar t+2^{224})/L$.

*The bound on $f$.* By the remark after Lemma 3, we pass to the game with $U$ independent keys that can be stolen, at the cost counted in part (a) of the corollary. Let $f$ be the probability of $`\mathsf{Forge}^*`$ there. Each reduction below makes one run, decrypts the hints, and outputs nothing unless a slot is accused whose account is unstolen and never signed $m$.

Case (D) is a second preimage at the address of $y$, so the reduction of Lemma 2 bounds it by $\mathsf{TCR}^U$. For the others, fix the account $u$ and stop if it is stolen. Split ($\mathrm S_F$) into Cover, where all selected leaves are opened, and the rest. The two distinguishers of Theorem 1 have all the secrets on the path, so they can test these events, and its step Cover applies to $(R,(\mathrm{root},m))$. It remains to bound two events in $G_2$.

For the rest of ($\mathrm S_F$), let $T$ be the first selected leaf that is unopened, and let $`x^*`$ be $\sigma_F$ XORed with the other selected secrets. Let $A(T,z)$ say that no layer differs from the table, that this leaf is $T$, and that $`x^*=z`$. It depends on $M_T$ only through $V_T$, and our event is the union of the $A(T,M_T)$. So the step Leaf applies as it stands.

For (S), draw one chain $`i^*`$ uniformly for each one-time key, apart from the run. Since $y'\ne y$, some chain has $`a'_i>a_i`$, so with probability at least $1/v$ the chosen one does. Let $`x^*`$ be $\sigma_l$ XORed with the true values of the other chains. Let $`\hat E^*`$ say that the layer $l$ exists, that $`a'_{i^*}>a_{i^*}`$, and that $`x^*`$, walked down from position $`a'_{i^*}`$, gives the revealed value of chain $`i^*`$. Then $`\Pr_2[\mathrm S]\le v\Pr_2[\hat E^*]`$. Define the games $H_p$ of Theorem 1 on the chosen chains only. A reduction draws the starts of all other chains, so it can decide $`\hat E^*`$, and in $H_1$ the input of the walk's last step is a preimage of a PRE target.

*Privacy.* The hops of Theorem B treat $ct$ as a string of fixed length, which is masked under a closed $k$, and is otherwise computed from a signature that the simulator makes. Both hold for hints. The bound on halts applies the extraction theorem to the last game, and uses Forge at one place: the first stray version shows the disclosed name of a note whose address has a disclosed blinding value $bl$. Accuse the first slot of that version that does so, and read "never signed $m$" as "$`m`$ is the $m$ of no plan". The three steps above then apply to the last game, which reads signing keys as in part (c) of the corollary. ∎

With the $N$-parameter values and $U=2^{30}$, $f$ has 127.9 bits. By Lemma 2(b), a random function meets the theorem's hypothesis up to about $L=2^{255}$, where the second term is $2^{-16}$ and $2^{-30}$ at the two times above. Adding the sponge's term $L^22^{-509}$ lowers that to $L=2^{253.6}$, which gives $2^{-14.7}$ and $2^{-29}$. This asks a good deal of $h$: it must resist about $2^{254}$ work on $2^{61}$ parameters, with $2^{79}$ targets under each, where set W alone relies on it up to $2^{240}$. The hypothesis is about a first stage that only builds the tables. One with $2^{256-61}$ calls of its own could find one of the parameters.

### Option Z: publish a digest

The bolder option encrypts nothing. The ciphertext and its wrapped keys give way to one port $`z=[h^{\mathsf{sz}}(k,\sigma)]_{32}`$, the first 32 bytes of a hash of the key $k$ and the signature $\sigma$, under a tag that nothing else uses. For a random $h$, whoever fixed $z$ must already have known $\sigma$, however late we extract it.

The game 2U expresses this. Its first stage plays the forgery game with $T$ calls and names one triple $(u,m,z)$, where key $u$ is unstolen and has not signed $m$. Its second stage receives the state of the first and all secret keys, and has mean time $\bar t$. It wins with a pair $(k,\sigma)$ that hashes to $z$, where $\sigma$ is a valid signature on $m$ under key $u$.

**Theorem 5 (a digest suffices for a random hash).** (a) Given Assumption R and a plain set, the safety theorem holds for option Z with $\mathsf{2U}(T,\bar t)$, on $U$ keys, in place of $U\cdot\mathsf{euf}$. For a searched set it holds in the answered form. (b) For programs that call a random $h$, with $V$ the number of calls in one verification,

```math
\mathsf{2U}(T,\bar t)\le\mathsf{Adv}(T+3V)+(\bar t+1)2^{-256}+T^42^{-772}.
```

*Proof.* (a) Drop Forge from Short. Call it a hit if the accused account is unrevealed and never signed $m$, and the witness for the accused slot holds a pair $(k,\sigma)$ that hashes to its $z$, with $\sigma$ valid under that account's $vk$. By step (iv) and clauses 4 and 5, a clean run with no collision and no hit has its $m$ signed, so the events are witnessed. The first stage draws the seeds and plays the main run with the keys of its game. It stops if another party queries $G$ at an unrevealed seed, or if two seeds agree, which costs what part (a) of the corollary counts. Otherwise this is the main run with those keys as its first answers of $G$, and it names the accused $(u,m,z)$. The second stage has the keys, so it makes Ext's replays exactly, and a hit is a win.

(b) The game itself never calls $h$ under the tag sz. An input under that tag which is first asked after the first stage meets $z$ with probability $2^{-256}$, and at most $\bar t+1$ are asked on average, the final test included. Otherwise the first stage asked the winning input. Four of its inputs share 32 bytes of output with probability at most $\binom T42^{-768}\le T^42^{-772}$. Barring that, at most three of them hash to $z$, and a forger that runs the first stage can verify each and output a valid one. ∎

The two parts do not join rigorously. The circuit computes $h$, so the program that part (a) builds contains $h$'s code, while part (b) needs $h$ to be an oracle. The designers' claim does not help, since 2U has two stages. It asks for a form of extraction from $h$, akin to the preimage awareness of [Dodis, Ristenpart and Shrimpton](https://eprint.iacr.org/2009/177) and the adaptive preimage resistance of [Lee and Park](https://eprint.iacr.org/2009/066). So option Z takes the random-oracle heuristic for a hash inside a circuit, which the flat design was built to avoid.

Both options give up something else as well. A holder of viewing keys can no longer decrypt a payment's signature to check that it was approved, and the Lean proof's step from theft to forgery (Section 9 of the flat ledger) does not apply. In the quantum analysis they lose the short witness $sw$ of [the reductions](../quantum-proofs/quantum-ledger-reductions.md), and Theorem B2(c) of [the privacy analysis](../quantum-proofs/quantum-ledger-privacy.md) for a disclosed $bl$. The privacy theorem is not carried over to option Z.

## 4. Costs

### The flat design

[We compute](../../code/signing/hash-signer-many-keys/counts/upload.py) the upload for a payment with two inputs and 20 years of history ($K=256$ epochs), first with set W's proof, and then with that proof's parameters retuned for each signer. *Calls* are the hash calls that verify one signature in the circuit. Cycles are for signing twice and comparing, on [an emulated Cortex-M4](../../code/signing/hash-signer-many-keys/device) with no wait states, at the mean length of search. They leave out the device's other checks, key derivation and key generation (32 million cycles for S0). Our signers need 3.7 to 4.6 kB of RAM. The cycles for SLH-DSA are those of [our firmware for it](../../code/shared/slh-signer).

| Signer | Chains | Signature, bytes | Calls | Million cycles | Upload, kB | Retuned |
|-|-|-|-|-|-|-|
| SLH-DSA-SHAKE-128f | 35 | 17,088 | 11,963 of 24 rounds | 1,890 | 366.1 | 361.9 |
| SLH-DSA-SHAKE-128s † | 35 | 7,856 | 3,959 of 24 rounds | 39,277 | 287.1 | 270.4 |
| All 20 † | 84 | 28,224 | 3,768 | 1,212 | 291.6 | 268.5 |
| P0 | 68 | 23,808 | 3,096 | 993 | 279.2 | 252.9 |
| S0 | 68 | 18,384 | 3,042 | 933 | 273.8 | 247.5 |
| R13 | 64 | 17,600 | 1,321 | 1,008 | 265.1 | 235.6 |
| F21, 21 layers † | 68 | 28,240 | 4,818 | 419 | 291.6 | 268.5 |
| S18 † | 76 | 23,040 | 3,402 | 1,094 | 286.4 | 263.3 |
| S18x11, 11 layers † | 76 | 20,000 | 2,907 | 1,750 | 275.4 | 249.1 |
| A18 | 70 | 21,680 | 3,156 | 1,057 | 277.1 | 250.8 |
| Option SE † | 68 | 38,464 | 3,211 | 1,043 | 256.3 | 230.0 |
| S0 with option Z † | 68 | 18,384 | 3,042 | 933 | 255.4 | 229.1 |
| R13 with option Z | 64 | 17,600 | 1,321 | 1,008 | 247.4 | 218.0 |

Circuits grow in whole *row blocks* of 8,192 rows, and one more would add 8 kB, or 11 kB retuned. The rows without a dagger take their number of blocks from [a prover](../../code/short-proofs/shorter-proofs-priced/payment-build) that lays the circuit out. For the others, [we count](../../code/signing/hash-signer-many-keys/counts/sets.py) the rows that the same layout needs, and this count agrees with the prover on S0, P0 and A18.

Our sets have 13 layers of height 5 unless marked. F21 has S0's widths, 21 layers of height 3 and 34 FORS trees of height 7. It signs faster and has the same bits, but decays more steeply, to 61 bits at $2^{68}$ messages. S18x11 has 11 layers of height 6 and 23 FORS trees, and is within 0.1 bit of S18. Option SE has 28 FORS trees.

P0 shows why inner values are cheap to widen. It has the same chains as S0 and only 54 more calls, so its extra 5.4 kB is just the longer ciphertext. A further factor $2^8$ in $N$ would add 1.2 kB. Option SE reaches the same 127.9 bits, apart from the second term of Theorem 4, with 23 kB less upload, although the device sends its host a much longer signature. Option Z saves about 1 kB more.

The standards have their own attractions. SLH-DSA-SHA2-128f also uploads 366 kB, but signs in 327 million cycles, about three times faster than S0 or R13. SLH-DSA also has validated firmware, hardware support and published proofs. ML-DSA-87 would upload 260.2 kB (233.9 retuned), less than any hash signer above that encrypts its whole signature, since its verifier [fits two row blocks](../../code/systems/flat-ledger-theorems-details/mldsa-rows/tables.py) (S6 of the flat ledger's supplement). Likewise ML-DSA-65 in two would upload 258.8 kB, and ML-DSA-44 in one 249.9 kB.

**Theft, classically.** Take Assumption R, ideal oracles, the designers' claim for $h$ and the random-function value for S0 or R13, at $2^{30}$ keys with at most $2^{64}$ messages under each. The ledger's bound on theft for set W then reaches 1/2 at $2^{120.2}$ work and $2^{-20}$ at $2^{105.6}$, against $2^{120.2}$ and $2^{106.4}$ before the signer's term is added. The same holds for freezing a note, apart from the term for failed delivery, though for R13 only in the answered form of Section 2. With the oracles built from [chained hash calls](../systems/hash-modes.md), [the 105.6 becomes 103.6](../../code/signing/hash-signer-many-keys/counts/levels.py). On [the ledger's set A](../systems/flat-parameter-set.md) the two figures are 105.9 and 103.9.

With the values of Theorem 1 in place of the random function's, [the bound for set W](../../code/signing/hash-signer-many-keys/counts/levels.out) with ideal oracles reaches 1/2 and $2^{-20}$ at 120.2 and 105.9 bits for P0 under the $N$-parameter assumption. Under one-key games it does so at 120.2 and 105.6 for All 20, but at 93.9 and 74.9 for S0. The 105.9 leaves out the first stage in $\mathsf{TCR}^N$, whose $2^{109}$ queries would add about $2^{-19}$ if counted as work. With a standard signer the bound keeps its term $U\cdot\mathsf{euf}$, which we do not evaluate.

**Theft, by a quantum attacker.** Theorem E runs the forger for the time of the whole ledger. We count that as $8(q+2^{64})$ queries, where $q$ are the attacker's and $2^{64}$ is the honest work for $2^{38}$ transactions, a far lighter load than Section 2 allows. The factor 8 is the quantum analysis's allowance for running each step reversibly and under control. So the reduction makes at least $2^{67}$ queries, and with 16-byte outer values, P0's included, the bound is vacuous. With 18 bytes throughout, and the hash taken as a random function, it reaches 1/2 at $q=2^{63.2}$, again leaving out failed delivery, but never falls below $2^{-7}$. The rest of set W's bound can fall to $2^{-31}$, and [matching that](../../code/signing/hash-signer-many-keys/counts/levels.out) takes 21-byte values throughout, with 30 FORS trees. These figures are heuristic, since the circuit computes $h$.

Theorem 1 avoids that heuristic, but at $2^{67}$ queries its term in UD (Section 2) makes it vacuous with either 18 or 21 bytes. At the generic values it needs inner values of at least 26 bytes, beyond the 24 that layouts 0 to 3 of Appendix A hold. It also needs outer values and digests $y$ of at least 18 bytes, even under the $N$-parameter assumption.

The honest work is classical, and a reduction with separate classical and quantum budgets, like those that [Cojocaru, Garay and Song](https://eprint.iacr.org/2023/798) study, should charge much less for it. As a sketch, let $q$ bound all of the attacker's steps. The honest work would then add only $8\cdot2^{64}\varepsilon_2$, which is $2^{-60}$ at 16 bytes. The signer's term would reach 1/2 at $q=2^{58.9}$ with 16 bytes and $2^{66.9}$ with 18, beside $2^{63.3}$ for the rest of set W.

### The recursive design

The recursive design checks signatures inside hash-based proofs that anyone can merge. [Its signer](recursive-hash-signer.md), which we call the *wide* set, uses BLAKE3 with 24-byte values. Theorem 1 suggests a *narrow* set, with 16-byte outer and 24-byte inner values, 65 chains of digit sum 70, 28 FORS trees and 8 test bits. Its circuit is that of Lemma 5′ there, with three 64-bit words along a chain and two at its end. [A short program](../../code/signing/hash-signer-many-keys/narrow/narrow.py) fixes its format.

| Set | One-key games | $N$ parameters | Random function | The same, quantum, at 1/2 | Bytes | Calls |
|-|-|-|-|-|-|-|
| Wide | 121.7 | 124.2 | 151.9 | 74.4 | 29,436 | 1,663 |
| Narrow | 97.9 | 127.3 | 127.9 | 62.4 | 21,684 on average | 1,350 |

The $N$-parameter column takes key derivation as an oracle, as in Lemma 3. That column and the one-key column take every term that is multiplied by $N$ to be stronger than BLAKE3's 128-bit target. The hash games have their generic values. Each PRF term, including those of key derivation, is given 165 bits, which is enough to absorb the factor $N=2^{30}$ and the constants. This is a hypothesis of the calculation, for at most $2^{69}$ inputs under each secret. Both signers stay within that limit, with one input for each FORS tree, one-time key and message, and in key derivation we impose it on the attacker. It matters because BLAKE3 compresses each input to a 256-bit chaining value (Section 3 of [the wide set's page](recursive-hash-signer.md)). Within the limit, a generic search for any one of these values costs at least $256-69=187$ bits, against 256 for the key. With the PRF terms at 128, the narrow set's 127.3 would be 95.6.

In two passes [on the emulator](../../code/signing/hash-signer-many-keys/narrow/run.py), the narrow set signs in 235 million cycles on average, and [the wide one in 301](../../code/signing/recursive-hash-signer/device.py). Its security is 24 bits lower under one-key games or a random function. The proofs are no smaller, since all mergeable proofs share one shape, and [circuits that check no signature fill it](../short-proofs/shorter-proofs-priced.md). Every figure inside these proofs is heuristic, and an extractor that runs $2^x$ times slower than the attacker lowers each by $x$ bits.

### Faults

All of these bounds need each one-time key to sign one digest. A fault can make it sign another, as in the attack of [Castelnovi, Martinelli and Prest](https://eprint.iacr.org/2018/102). So can two builds of a searched set that search differently from one seed. Signing twice and comparing detects only unequal faults. For our own sets, [we sampled](../../code/signing/hash-signer-many-keys/counts/faults.py) ideal digits to estimate how many tries a forger then needs. The table gives the medians as $\log_2$; a better attack may need fewer.

| | Wide | Narrow | R13 | A18 | S18 | S0, P0, F21 |
|-|-|-|-|-|-|-|
| Two digests under a one-time key | 63 | 54 | 54 | 52 | 42 | 37 |
| Three digests | 41 | 35 | 35 | 31 | 22 | 19 |
| Two builds sign one message | 58 | 49 | 48 | 46 | no search | no search |

Option SE has the digits of S0, and so its figures. The spread is large: over 23,400 samples, two digests leave from $2^{15}$ to $2^{65}$ tries for S0 and from $2^{41}$ to $2^{71}$ for R13, and an attacker with several such keys picks the cheapest.

None of the sets is designed to resist faults, and the bounds cover no other kind either. Section 9 of the stateless signer shows simpler ones that draw the seed from a device that repeats its work and compares.

## Related work

[Hashimoto, Ogata and Sakai](https://eprint.iacr.org/2025/115) study tight security under adaptive corruptions, and analyze hypertrees of Lamport keys in that setting. [Boschini, Dahari, Naor and Ronen](https://eprint.iacr.org/2023/1754) also make the secrets of SPHINCS+ longer than its public values, so that a signer can prove that a forgery occurred. [Hülsing, Rijneveld and Song](https://eprint.iacr.org/2015/1256), in their Section 5.1, need a random oracle only to expand a seed, much as Lemma 3 does. [Note 000011](../../../000011-bitcoin-upgrade/appendices/g-many-keys.md) proves a many-key bound for SHRINCS with random functions, by the method of our proposition.

On the practical side, [Kudinov and Nick](https://eprint.iacr.org/2025/2203) tune hash-based signatures for Bitcoin, [Karl, Schupp and Sigl](https://eprint.iacr.org/2023/1767) measure SPHINCS+ on TurboSHAKE, and [Chen, Dong, Newton and Wang](https://eprint.iacr.org/2024/649) adapt it for use inside a proof.

[The code](../../code/signing/hash-signer-many-keys) has the signers and the scripts behind the figures, and runs the reductions of Theorems 1 and 4 at toy widths.

## Appendix A. Byte format of the flat sets

Letters, type numbers and the order of layers are local to the two appendices, and $n$ and $s$ now count bytes. A set has $L$ layers of height $ht$, with layer 0 the lowest, and $k$ FORS trees of $2^a$ leaves. It uses one of five layouts, of which 0, 3 and 4 are plain, 1 is pooled and 2 is searched. Layout 4 is that of option SE. Each set has [a test vector](../../code/signing/hash-signer-many-keys/checks/vectors.out).

| Set | Layout | $n,s$ | $v$ | $a,k$ | $ht,L$ | $sh$ | $b_1,b_4$ |
|-|-|-|-|-|-|-|-|
| S0 | 0 | 16, 16 | 68 | 8, 22 | 5, 13 | 40 | 9, 9 |
| P0 | 0 | 16, 21 | 68 | 8, 28 | 5, 13 | 40 | 9, 9 |
| F21 | 0 | 16, 16 | 68 | 7, 34 | 3, 21 | 39 | 9, 9 |
| R13 | 1 | 16, 16 | 64 | 8, 22 | 5, 13 | 40 | 9, 3 |
| A18 | 2 | 18, 18 | 70 | 8, 25 | 5, 13 | 40 | 10, 4 |
| S18 | 3 | 18, 18 | 76 | 8, 25 | 5, 13 | 40 | 11, 4 |
| S18x11 | 3 | 18, 18 | 76 | 8, 23 | 6, 11 | 40 | 11, 4 |
| All 20 | 3 | 20, 20 | 84 | 8, 28 | 5, 13 | 40 | 13, 5 |
| SE | 4 | 32, 32 | 68 | 8, 28 | 5, 13 | 40 | 17, 7 |

Integers are little endian, and $\mathrm{fl}(x,j)$ fills $x$ with zero bytes to length $j$. Let $h(d;w;j)$ be the first $j$ bytes of TurboSHAKE256, with domain byte 1F, on $d$ followed by $w$ as 7 bytes. An address word, whose omitted fields are 0, is

```math
\mathrm{wd}(\mathrm{type},\mathrm{layer},\mathrm{leaf},\mathrm{height},\mathrm{index})=\mathrm{type}\cdot2^{44}+\mathrm{layer}\cdot2^{sh}+\mathrm{leaf}\cdot2^{32}+\mathrm{height}\cdot2^{24}+\mathrm{index}.
```

The word that closes a call also gains $sg\cdot2^{51}$, where $`sg<32`$ is the signer's tag among the ledger's tags for $h$. A word inside $d$ does not. A tree number $tr$ has 8 bytes, $m$ has 32, $ad=P\Vert tr$ and $vk=P\Vert\mathrm{root}$. The key $K_1\Vert K_2\Vert P$ is the first 96 bytes of $G$, under the signer's role, on the 32-byte seed, $\mathrm{fl}(pid,32)$ and an 8-byte account number.

**Calls.** A short call $C(ad,w,x,x';j)$ is $h(\mathrm{fl}(x,24)\Vert ad\Vert\mathrm{fl}(x',24)\Vert ad;w;j)$ in layout 0, $h(ad\Vert\mathrm{fl}(x,24)\Vert ad\Vert\mathrm{fl}(x',24);w;j)$ in layouts 1 to 3, and $h(\mathrm{fl}(x,32)\Vert P\Vert\mathrm{fl}(x',32)\Vert\mathrm{fl}(tr,32);w;j)$ in layout 4. By default $x'$ is empty and $j=n$. A long call $\mathrm{Lg}(ad,w,d;b)$ is $h(\mathrm{fl}(ad\Vert w\Vert d,136b-8);\mathrm{type}\cdot2^{44};n)$, with $w$ as 8 bytes and the type taken from $w$.

**Secrets.** Let $c=8\lceil s/8\rceil$ and $g=\lfloor128/c\rfloor$. Secret $i$ under $(tr,w)$ is the $s$ bytes from offset $c(i\bmod g)$ of $h(\mathrm{fl}(K_1\Vert tr,128);w+\lfloor i/g\rfloor;128)$. For the one-time key at leaf $u$ of tree $tr$ in layer $l$, chain $i$ starts from secret $i$ under $\mathrm{wd}(5,l,u)$. FORS secret $(t,j)$ is secret $t2^a+j$ under $\mathrm{wd}(6,0,u)$.

**Chains.** Step $j=0,1,2$, counted from the start, replaces $x$ by $C(ad,\mathrm{wd}(0,l,u,0,\iota),x)$, with $s$ bytes of output if $`j<2`$ and $n$ otherwise. The index is $\iota=64\lfloor i/10\rfloor+4(i\bmod10)+j$, or $4i+2-j$ in layout 1. Step 2 gives the end $e_i$.

**Trees.** A leaf is $`\mathrm{Lg}(ad,\mathrm{wd}(1,l,u),e_0\Vert\dots\Vert e_{v-1};b_1)`$. In layout 1 it is instead $h(\mathrm{fl}(ad\Vert\mathrm{wd}(1,l,u),136)\Vert E;2^{44};n)$, where the word has 8 bytes and $E$ is eight groups of eight ends with 8 zero bytes between groups. The node at height $j\ge1$ and position $q$ is $C(ad,\mathrm{wd}(2,l,0,j,q),\mathrm{left},\mathrm{right})$. $\mathrm{Top}(l,c)$ is the node at height $ht$ with $c$ as its index, and the root is $\mathrm{Top}(L-1,0)$ of tree 0.

**Digest.** $R=h(\mathrm{fl}(K_2\Vert\mathrm{root}\Vert m,128);8\cdot2^{44};32)$ and $\Delta=h(\mathrm{fl}(X,128);7\cdot2^{44};64)$. Here $X$ is $R\Vert vk\Vert m$ in layout 0, $vk\Vert R\Vert m$ in layout 1, and $\mathrm{fl}(vk,64)\Vert R\Vert m$ otherwise. $J_t$ is bits $at$ to $at+a-1$ of the first 32 bytes of $\Delta$, and $I$ is its last 32 bytes modulo $2^{ht\cdot L}$. Layer $l$ uses leaf $u_l=\lfloor I/2^{ht\cdot l}\rfloor\bmod2^{ht}$ of tree $\lfloor I/2^{ht(l+1)}\rfloor$.

**FORS** uses the $ad$ and $u$ of layer 0. Leaf $(t,j)$ is $C(ad,\mathrm{wd}(3,0,u,0,t2^a+j),\mathrm{secret})$. The node at height $j$ above leaf $(t,j')$ is $C(ad,\mathrm{wd}(3,0,u,j,\lfloor(t2^a+j')/2^j\rfloor),\mathrm{left},\mathrm{right})$. The FORS key is $\mathrm{Lg}(ad,\mathrm{wd}(4,0,u),\mathrm{roots};b_4)$.

**Digits.** Layer $l$ signs $y_l$. Let $\delta_i$ be bits $2i$ and $2i+1$ of that digest, and $`S_i=\delta_0+\dots+\delta_{i-1}`$. The signer takes $d_i$ steps on chain $i$, so the digit of Section 1 is $a_i=3-d_i$.

In a plain layout, let $M_0$ be the FORS key and $`M_{l+1}=\mathrm{Top}(l,0)`$. Then $y_l=M_l$ in layouts 0 and 3, and $y_l=C(ad,\mathrm{wd}(9,l,u_l),M_l;16)$ under the $ad$ of layer $l$ in layout 4. Every digest is valid. For $`i<v-4`$ we have $d_i=\delta_i$, and $`d_{v-4+j}`$ is bits $2j$ and $2j+1$ of $`\sum_{i<v-4}(3-d_i)`$.

In layouts 1 and 2, $y_0=C(ad,\mathrm{wd}(9,0,u,0,c_0),\text{FORS key})$ under the $ad$ and $u$ of layer 0, and $`y_{l+1}=\mathrm{Top}(l,c_{l+1})`$. Each counter is the least, from 0, that makes its digest valid, and the signer refuses if none below $2^{24}$ does. In layout 2, a digest is valid if $`S_{70}=105`$ and bits 140 to 143 are zero, and $d_i=\delta_i$. In layout 1, it is valid if $`S_{64}=72`$ and the running sum stays in the *window* $\vert S_i-f_i\vert\le8$ for $`i<64`$, where $f_i=\lfloor9i/8\rfloor$. There $d_i=3-\delta_i$.

**The signature** $\sigma$ starts with $R$. Layouts 1 and 2 follow it with $`c_0,\dots,c_{12}`$ in 3 bytes each and 9 zero bytes, and layout 3 with enough zero bytes to make the whole length divisible by 16. Then come, for each $t$, the secret $(t,J_t)$ and its $a$ siblings from the bottom up. Last come the layers from the bottom up, each with its $v$ chain values, filled to $s$ bytes, and its $ht$ siblings. The device omits the fills, so that for P0 it sends 22,733 bytes on average. The hints of option SE are $R$, $\sigma_F$ and then $M_l,\sigma_l$ for each layer from the bottom up.

**The verifier** Vf recomputes $\Delta$, the FORS key, the $y_l$ and the tops. On chain $i$ it takes steps $d_i$ to 2 and cuts the end to $n$ bytes. It checks the length, the zero bytes before the FORS secrets, the validity of each $y_l$ and the root. It does not check that the counters are least. Nor does it read the fill of a value with $d_i=3$, which leaves $\mathsf{Adv}$ unchanged, since a forgery needs a new message. The window only shrinks the set of valid digests, so it can only lower $\mathsf{Adv}$.

The closing word determines the type, and the type determines how the input is laid out. In every set the fields of wd stay within their bits, and $`tr<2^{60}`$. So calls with different $(tr,w,\mathrm{data})$ have different inputs, and distinct objects have distinct $(tr,w)$, which is Lemma 1 of the stateless signer for this format. At type 9 in layouts 1 and 2, and at searched tops below the root, the index belongs to the message and not to the address.

## Appendix B. The verifier as a circuit

These equations cover the sets of Appendix A. They replace the signature's equations in S1 of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), and use its hash calls, AND constraints, gates and adders. S1 also has equations for the *plan*, the part of a payment that the device approves. There the call vk reads this $vk$, and the key stream st is squeezed to the length of $\sigma$, or of the hints. With option Z, the squeezes and the calls and gate that wrap $k$ (w1, w2 and the gate on $wr$) go.

Below, $+$ on bits and strings is XOR. As in Section 3, $k$ is the key of clause 5, and $ct$ and $z$ are the ports. The hash $h^{\mathsf{sz}}(k,\sigma)$ is $h$ on $k\Vert\sigma$ filled to $136b-8$ bytes, for a constant $b$ of the set, under a closing word that no other call uses.

The bits of $\sigma$ are in the witness. Each call of Vf other than a chain step is one call of the circuit, with the blocks of a long call chained. Outside (E2), it reads the parts of $\sigma$, chain ends and cut outputs that Vf gives it, and $P$ from $vk$. Each bit of its input is then a constant or an XOR of named bits, laid out as in Appendix A.

A short call's input has two 64-byte halves $I_a$ and $I_b$, which both hold $ad$ except in layout 4. The circuit offers the product $MX=s_1(I_a+I_b)$ with a selector bit $s_1$, which is $s_1(x+x')$ in the value field. In layout 4 the equations read $MX$ only there, and tie $P$ and $tr$ directly. We use it both to order two siblings and to pick the end of a chain.

**(E1) Frame.** One call gives $\Delta$ from $R$, the plan's $vk$ and the public $m$. The indices $J_t$, $u_l$ and $tr$ are copies of its bits. In layouts 2 and 3 the fill of $\mathrm{fl}(vk,64)$ is tied to 0, and in layout 3 so are the zero bytes after $R$. In layouts 1 and 2 the 9 zero bytes and the root's index are tied to 0, and the 24 bits of $c_0$ and $`c_{l+1}`$ are copied into the indices of $y_0$ and $\mathrm{Top}(l,\cdot)$. Each $y_l$ is tied to the output that defines it, and the last top to the root. Finally $\sigma+h^{\mathsf{st}}(k)=ct$. With option Z, chained calls instead compute $h^{\mathsf{sz}}(k,\sigma)$, whose first 32 bytes are tied to $z$. With option SE, each hint is an XOR of named bits, and the hints take the place of $\sigma$ in the tie to $ct$.

**(E2) Climbing a tree**, in a layer or in FORS. $I_a+MX$ holds the output below, cut to $n$ bytes, and $I_b+MX$ holds the sibling, each beside $ad$ and zero fill. At height $j$, the selector is bit $j-1$ of $u_l$ or $J_t$.

**(E3) Fixed chains** (all layouts but 1). The circuit always makes three calls, and then picks the right value as the end. Let $d_i$ have high bit $d'$ and low bit $d''$, and let an AND constraint give $\pi=d'd''$. Put

```math
\kappa_0=\pi,\qquad\kappa_1=d'+\pi,\qquad\kappa_2=d''+\pi,\qquad\kappa_3=1+d'+d''+\pi.
```

Call $j=0,1,2$ has input $x_j$, empty $x'$, selector $\kappa_j$ and step number $(d_i+j)\bmod4$, which is affine in $d'$ and $d''$. Here $x_0$ is the signature's value, and $`x_{j+1}`$ is the output of call $j$ cut to $s$ bytes. On $n$ bytes, $e_i=MX_0+MX_1+MX_2+\kappa_3x_3$, where a gate gives the last product.

**(E4) Sums.** An adder is the gadget Add, without its bound $2^{56}$. We cut its two 64-bit words into fields, so that it does many small additions at once, and tie all unused bits to 0.

In layouts 0 and 4, adders 0 and 1 add the complemented digits of the two words of $y$ pairwise, in 4-bit fields. Adder 2 adds their sums, again in 4-bit fields. Adders 3 to 6 add the two halves of each field of 8, 16, 32 and 64 bits of the previous sum. Bits 0 to 7 of the last sum are $`d_{v-4},\dots,d_{v-1}`$. In layout 3, $y$ has a third word with 8 or 16 digits. Two more adders treat it as adders 0 and 3 treat theirs, and another adds the result to that of adder 3, in 8-bit fields, before adder 4.

In layout 2, adders 0 and 1 add 21 and 14 of the 35 pairs of digits, in 3-bit fields. Adder $r=2,\dots,7$ adds pairs of earlier fields, each used once and the oldest first, in fields of $r+2$ bits. They take 16, 9, 5, 2, 1 and 1 pairs. The last field is tied to 105 on 9 bits, and bits 140 to 143 of $y$ are tied to 0.

**(E5) Pooled chains** (layout 1). A layer has 72 calls, of which chain $i$ owns those from $S_i$ to $`S_{i+1}-1`$. The circuit tracks $S_i$ as a vector $B_i$ with a single 1. The window lets that vector have only the 17 positions $f_i-8,\dots,f_i+8$, and lets each call connect only to nearby chains.

Write $`[X]_j`$ for the bit at position $j$, which is 0 out of range, $X^{\uparrow}$ for a shift up by one position, and $1_j$ for a unit vector. If $\delta_i$ has high bit $b'$ and low bit $b''$, AND constraints give

```math
U_i=b'B_i,\qquad V_i=b''U_i,\qquad Y_i=(1+b'')(B_i+U_i),\qquad\zeta_i=(1+b')(1+b'').
```

We require $B_0=1_0$, $`B_{64}=1_{72}`$ and, cut to its range,

```math
B_{i+1}=Y_i+(B_i+U_i+Y_i)^{\uparrow}+(U_i+V_i)^{\uparrow\uparrow}+V_i^{\uparrow\uparrow\uparrow}.
```

The routing is linear in these bits. With $U=\sum U_i$ and $V=\sum V_i$:

- $`\beta(j,i)=[B_i+Y_i]_j`$ marks the first call of chain $i$, and $`\alpha(j,i)=[B_{i+1}+Y_i]_{j+1}`$ its last.
- $\chi=U^{\uparrow}+V^{\uparrow\uparrow}$ marks the calls that continue a chain.
- $p_j$, with high bit $`[V]_j`$ and low bit $`[U+V+V^{\uparrow}]_j`$, counts the steps left after call $j$.
- $\tau_j$, the owner of call $j$, is the XOR over $`0<i<64`$ of $(i\oplus(i-1))N_i(j)$. Here $N_i(j)$ is the XOR of the bits of $B_i$ at positions up to $j$, and is 1 from $j=f_i+8$ on.

Call $`j<72`$ has index $4\tau_j+p_j$, input $x_j$ and output $O_j$, cut to $n$ bytes. With $w_i$ the signature's value on chain $i$, $g=\lfloor j/8\rfloor$ and $r=\lfloor i/8\rfloor$,

```math
x_j=\chi_jO_{j-1}+\sum_{i=7g-7}^{7g+14}\beta(j,i)\,w_i,\qquad e_i=\zeta_iw_i+\sum_{j=9r-8}^{9r+16}\alpha(j,i)\,O_j.
```

Values out of range are 0. Each product of a bit and a value is a constraint of degree 2 on tied copies of both.

**Lemma (signer constraints).** Take a set of Appendix A, and any $vk$, $m$ and $\sigma$ of the set's lengths, any $k$ and any $ct$ (or $z$). The remaining bits can be chosen to satisfy (E1) to (E5) if and only if $\mathrm{Vf}(vk,m,\sigma)=1$ and $ct=\sigma+h^{\mathsf{st}}(k)$ (or $`z=[h^{\mathsf{sz}}(k,\sigma)]_{32}`$, or for SE the same tie with the hints of $\sigma$).

*Proof.* As in Lemma R of [the flat ledger's supplement](../systems/flat-ledger-theorems-details.md), the constraints of a call force the true output, and an adder gives the integer sum modulo $2^{64}$. So (E1) gives $\Delta$, the indices, the zero bytes, and $ct$ or $z$.

In (E2), adding $MX$ to both value fields is the identity if $s_1=0$ and the swap if $s_1=1$. So the call's input is that of Vf's node.

In (E3), $\kappa_j=1$ exactly when $j=3-d_i$. As $x'$ is empty, $MX_j=\kappa_jx_j$. So $e_i$ is $`x_{3-d_i}`$ cut to $n$ bytes, which steps $d_i$ to 2 reach from the signature's value. Later calls enter $e_i$ only multiplied by 0.

In (E4), the fields of layouts 0 and 4 hold at most 6, 6, 12, 24, 48, 96 and 192. In layout 3 the further fields hold at most 6, 12 and 36, and the last sum is at most 240. In layout 2 a field is wider than both its terms. So no carry leaves a field. Each digit enters once, and the last field is the checksum or $`S_{70}`$.

In (E5), for $\delta_i=0,1,2,3$ in turn, the vector $Y_i$, $B_i+U_i+Y_i$, $U_i+V_i$ or $V_i$ equals $B_i$, and the other three are 0. So $`B_i=1_{S_i}`$ while the running sum stays in its window, and $B_i=0$ ever after. As $`f_{64}=72`$, the equation $`B_{64}=1_{72}`$ is Vf's test of validity. Suppose that it holds.

The intervals $`[S_i,S_{i+1})`$ then partition the 72 calls. If $\delta_i>0$, then $`\beta(\cdot,i)=1_{S_i}`$ and $`\alpha(\cdot,i)=1_{S_{i+1}-1}`$. If $\delta_i=0$, both vanish, since $`Y_i=B_i=B_{i+1}`$. The intervals are disjoint, so terms of different chains never meet. Hence $\chi$ marks the calls that start no interval, and $`p_j=S_{i+1}-1-j`$ on the interval of $i$. Since $N_i(j)=1$ exactly when $S_i\le j$, and $S_i$ is monotone, $\tau_j$ telescopes to the greatest $`i<64`$ with $S_i\le j$, which owns $j$.

The ranges of the sums lose no term. If $\vert j-f_i\vert\le8$ with $g\le8$ and $`i<64`$, then $7g-7\le i\le7g+14$. And $`f_{i+1}`$ lies between $9r+1$ and $9r+9$, so $`S_{i+1}-1`$ lies between $9r-8$ and $9r+16$. By induction on $j$, the calls of chain $i$ walk $w_i$ through the indices $4i+\delta_i-1,\dots,4i$. These are Vf's steps $d_i$ to 2, so $e_i$ is Vf's end.

Induction over FORS and then the layers shows that every $y_l$ and the last top are Vf's, so the ties to constants and to the root are Vf's tests. Conversely, in the same order, each named bit other than those of $vk$, $m$, $\sigma$ and $k$ is defined by one equation from earlier bits. (Idle calls, bytes 16 to 20 of the value field of $MX$ in P0, and $MX$ outside the value field in layout 4, have no further ties.) The equations that remain are those tests and the tie to $ct$ or $z$. ∎
