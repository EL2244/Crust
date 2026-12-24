# A ledger from the soundness of single proofs

To prove that a shielded ledger creates no money, a reduction first needs the witness of every payment. When proofs verify other proofs, it is usual to [assume that the witnesses can be extracted](../../07-recursion.md). Could we assume only that each proof is *sound*, so that nobody can prove a false statement?

For the proofs that wallets make, and for those that merge them, we can. Let every payment travel with its witness encrypted under a public key. In the real ledger that key is a hash of public constants, and nobody has a decryption key. In the security proof the reduction substitutes a key of its own, runs the attacker once, and decrypts. If a witness is faulty, it follows the fault down one path of the merge tree to one false proof, a hash collision or a solved lattice problem.

Building on this, Theorem U proves supply integrity, the guarantee that no value is created, and spend authority, the guarantee that only approved spends pass. For the block proof, though, Theorem U still relies on extraction, with the oracle modelled as ideal. The drawbacks are an upload of at least 401 kB instead of 158, and merged proofs that grow at every level, which forces a cap on merging.

## 0. The idea and the result

### The ledger that we edit

[The recursive design](recursive-design.md) checks sums and signatures inside hash-based proofs. We start from its *bounded-depth variant*, in which nobody merges and a block proof, the *seal*, verifies the wallets' proofs directly. Sections marked § and labels in square brackets refer to *the core*, the rules in Appendix A of [its specification](recursive-design-specification.md). Its games are in Appendix B and its theorems in Appendix D.

A transaction, or *bundle*, is made of spends and outputs (*actions*) in *groups* of four. Its public *body* has a *descriptor* for each group, a hash that commits to the group's actions and keys. A *device* holds the seed and signs, and the computer that drives it, the *host*, makes two *wallet proofs* per group.

The proof $S$ shows that the account signed, with $t$ keys if its threshold is $t$. The proof $V$ shows that the sums are right, that the spent notes exist under an *anchor* (a digest of a recent state of the chain), and that they are unspent. A note has one nullifier for each *epoch* of 4,096 blocks. So $V$ in turn verifies a *history proof*, whose *reads* show the nullifiers absent from the sorted trees of past epochs.

### Decrypt, then follow one path

Soundness alone says little about a statement made of hashes. A Merkle root has so many preimages that we expect a path to it from any note at all, though nobody can find one. So "there is a path from my note to the root" is nearly always true. But "this ciphertext holds a path from my note to the root" can be false, and whoever has the decryption key can tell. We therefore put the encrypted witness into each wallet proof's instance, and prove that the plaintext is valid.

Merging would bury these ciphertexts. So the part of $V$'s encrypted witness that describes the actions also travels beside the body, as a *rider* that the descriptor binds. The seal proves knowledge of the riders and proofs, which are then dropped. The seal has a hash of its own, which no circuit computes, so the reduction can extract from it in the random-oracle model. It decrypts every rider and rebuilds the Merkle paths from the chain. Either it now has a witness for every group, or it can name a faulty one.

It remains to blame the fault on one proof. For this, each *merge proof* carries a *selective digest* of the proofs that it verifies. The reduction can make the digest's key so that one position of its choice can be read back, and under LWE the attacker cannot tell which.

Suppose that sixteen groups are merged four at a time, in two levels or *ranks*, and that the seventh does not balance. Before the run, the reduction guessed one of the four merge proofs under the top, and one of the four $V$ proofs under that. With probability 1/16 its guesses lead to the seventh group. It reads the top proof's digest. If this holds no valid proof that covers the group, the top proof has proved something false. Otherwise the reduction has a proof of lower rank, and repeats. At the bottom is an accepted wallet proof that, barring a hash collision, is about the very ciphertext that decrypted to nonsense.

The guessing costs a factor $W$, the product of the ranks' *arities* (here $4\cdot 4$), which we call the *loss*. Theft is handled by the same walk, down to an $S$ proof whose plaintext holds a forged signature. So $V$ witnesses come all at once, while after merging an $S$ witness comes only for one named group, with probability $1/W$.

No digest from which a proof can be read is shorter than that proof, and for this reason each rank is bigger than the one before. We estimate around 1.7 MB for an object that covers 512 groups in five ranks (Section 7). In [the recursive design](recursive-design.md), which assumes extraction, a merge proof keeps its size, of 81 or 128 kB by variant.

### What we get

The edited ledger with $d$ ranks is labelled A+$`d`$, borrowing the specification's letter for the bounded-depth variant. Its variants are set out in the table below. They share the assumptions of a secure hash and signature, correct circuits and public parameters sampled without secrets. The remaining symbols are defined in Section 1. CS and SND are two notions of soundness that concern one proof, DEL is soundness of the history proof, and $G$ is the seal's hash.

| Variant | Further assumptions | Loss | Attackers |
|-|-|-|-|
| No merging (A+0) | $G$ ideal; CS of $V$ and $S$; DEL; Module-LWE | 1 | quantum |
| $d$ ranks (A+$`d`$) | those of A+0; CS at each rank, which includes SIS for the merge proof of Section 7; LWE; $t\le 2$ | $W$ | quantum |
| Line tags, no merging (Lemma T) | $G$ ideal; SND of $V$ and $S$; DEL | 1 | classical |
| No seal (Corollary O) | those of A+$`d`$ without $G$; a trusted setup | $W$ | quantum |

*Line tags* substitute hashing for the public-key encryption. A proof of work obliges the wallet to disclose the key that masks its witness to any party observing its queries to $G$, and only the reduction observes them. Line tags lengthen each bundle on the chain by 292 bytes. They are still an option for the wallet proofs of the merging variants, again for classical attackers only and with an overhead that increases with $W$, while the merge proofs retain the encryption.

The quantum bounds are weak at the sizes whose costs we estimate. They reach $1/2$ at about $2^{64}$ queries, or $2^{60}$ with five ranks. These figures drop to $2^{33}$ and $2^{30}$ for the variants with a seal if the reduction lacks quantum random-access memory. On a chain of 40 years they drop further, to $2^{18}$ and $2^{11}$. For the variants with a seal, all these figures presume a practical seal, which remains open (Sections 7 and 8).

What we gain is the form of the assumptions. The bounded-depth variant assumes that security passes from an ideal hash to a real one at each of three layers: the seal, the wallet proofs and the history proof. The first and last stay, as the ideal $G$ and DEL. The middle one becomes two separate games about one proof each, which somebody could win without counterfeiting anything. That makes it easier to refute, though it is no evidence that it holds. In return we assume more, about larger circuits.

The result is for the shielded pool under one set of rules. Chains that cross a network upgrade remain open, as does the transparent pool of public coins. The result does not cover the variants that merge to any depth, and A+$`d`$ does not meet the specification's game for merging.

## 1. Assumptions

Each assumption is a game that no efficient attacker should win with more than negligible probability, and in a bound its name stands for the attacker's advantage. Against quantum attackers we assume the same games. The games are for one *branch row*, a set of consensus parameters and circuits, and each further row would add its own terms. Throughout, the circuits express their stated relations, each type of proof has fixed lengths, and the id of a transparent input never recurs.

### The soundness of one proof

*Culpable* soundness asks the attacker to prove a false statement and also to show that it is false. We use the definition in Appendix J of [Fauzi and Lipmaa](https://eprint.iacr.org/2015/1112), who follow [Groth and Lu](https://doi.org/10.1007/978-3-540-76900-2_4), and [Groth, Ostrovsky and Sahai](https://eprint.iacr.org/2005/290).

**CS (adaptive culpable soundness).** Let $R^{\mathrm{guilt}}$ be a polynomial-time relation that pairs instances outside a language $L$ with *witnesses of guilt*. A setup outputs $\mathsf{gk}$, which holds a circuit and perhaps secrets. The proof system $\Pi$, with verifier $\mathsf{ver}$, reads only the circuit, and draws a string $\mathsf{crs}$ for it. The attacker gets $\mathsf{crs}$ and all of $\mathsf{gk}$. It wins by outputting $(u,\pi,w^{\mathrm{guilt}})$ such that $\mathsf{ver}$ accepts $(u,\pi)$ and $(\mathsf{gk},u,w^{\mathrm{guilt}})\in R^{\mathrm{guilt}}$.

Lemma 1 gives one setup and one $R^{\mathrm{guilt}}$ for each type of proof, or two at rank 1. The secrets there are the decryption keys, which the setup draws. An instance is guilty if its plaintext fails, and $w^{\mathrm{guilt}}$ can be empty. In the shuffle of Fauzi and Lipmaa, the attacker instead picks the encryption key and hands in its secret key as $w^{\mathrm{guilt}}$. Their attackers are also non-uniform, whereas our reductions are uniform. So we need CS, SND and DEL only for uniform attackers, as with Brk below. This matters where $\mathsf{ver}$ hashes part of $u$ under no key from the setup, since advice could then hold a collision.

**SND (adaptive soundness).** The game is the same, with no witness of guilt. The attacker wins if $\mathsf{ver}$ accepts and $u$ is outside the circuit's language. This implies CS for that language, but in general a win cannot be recognized efficiently.

The history proof needs another notion. Its instance holds only a short digest $\mathsf{hist}$ of the past epochs, so by counting nearly every instance is true. But the data behind the digest are public, and we can make the attacker supply them. This is the soundness of delegation, as in Definition 8 of [Choudhuri, Jain and Jin](https://eprint.iacr.org/2021/808). The history proof shares *ports* $(\mathsf{ka},\mathsf{lo},\mathsf{use})$ with $V$: a key whose nullifier in epoch $f$ is $`H_{\mathsf{fin}}(\mathsf{ka},f)`$, a first epoch, and a bit that says whether the port is used.

**DEL (soundness of delegation).** The setup draws the history proof's $\mathsf{crs}$ and $\mathsf{chainid}$, the 32-byte constant that §0 puts into every hash. The attacker outputs a proof and a padded input, made of that $\mathsf{chainid}$, ports, and the sets $`F_0,\dots,F_{e-1}`$ of values published in $e\le 2^{20}$ epochs. The machine $M_H$ accepts the input if, for each used port and all $`\mathsf{lo}\le f<e`$, the value $`H_{\mathsf{fin}}(\mathsf{ka},f)`$ lies outside $`F_f\cup\{0,2^{256}-1\}`$. The attacker wins if $M_H$ rejects but the history proof's verifier $V_H$ accepts, on these ports and the $\mathsf{hist}$ that §13 computes from the sets.

For our prover, with a real hash, these three are our own assumptions about these particular circuits. Fiat–Shamir can fail for other circuits or hashes, as [Bartusek et al.](https://eprint.iacr.org/2019/997), [Khovratovich, Rothblum and Soukhanov](https://eprint.iacr.org/2025/118) and [Fenzi](https://eprint.iacr.org/2026/1838) show.

### Hashes, signatures and lattices

**Brk.** The attacker lists inputs to the ledger's hashes that include a collision, within or across domain tags, or a preimage of 0. The hashes are unkeyed, so here attackers are uniform and our reductions explicit.

**EUF.** The attacker forges in the game used by Lemma 3 of [the design's end-to-end analysis](recursive-design-end-to-end.md), where keys come from seeds, the seeds' other subkeys are shown, and devices can be corrupted.

**Wrap.** A witness is masked with a stream $\mathsf{St}(k,\mathsf{iv})$, which for soundness may be any function, and the key $k$ is *wrapped* in a ciphertext $\mathsf{ct}$. There is a generator $(\mathsf{ek},\mathsf{dk})\leftarrow\mathsf{KG}$, and a relation $\mathsf{Wr}(\mathsf{ek},\mathsf{ct};k,\mathsf{rr})$ that circuits check, with randomness $\mathsf{rr}$.

- W1. $\mathsf{Wr}$ implies $\mathsf{Dec}(\mathsf{dk},\mathsf{ct})=k$, however $\mathsf{rr}$ was chosen.
- W2. A generated $\mathsf{ek}$ can be told from a uniform one with advantage at most $`\mathsf{lw}_0`$.
- W3. Under a uniform $\mathsf{ek}$, $n$ honest wraps with true randomness are within $e_W$ of $n$ independent draws from a fixed distribution, even given their keys.

The main parameter set of [our lossy key wrap](../delivery/lossy-key-wrap.md) does this in 3,008 bytes, with $`\mathsf{lw}_0=2\,\mathsf{MLWE}(8,7,2)+2^{-60.7}`$. The Module-LWE instance is that of ML-DSA-87, and the last term pays for the rare keys that $\mathsf{KG}$ must discard so that W1 always holds. The same formulas, evaluated at that page's long-code set, give four Module-LWE terms and $2^{-179}$, while $e_W$ for $2^{64}$ wraps rises from $2^{-101.9}$ to $2^{-78}$.

**Sel.** The selective digest $D$ of values $y_1,\dots,y_a$ is a somewhere-extractable commitment (Section 3.5 of Choudhuri, Jain and Jin). It has a generator $(\mathsf{sel},\mathsf{td})\leftarrow\mathsf{SG}(j)$, aimed at *slot* $j$, and a relation $\mathsf{Op}(\mathsf{sel},D;y_1,\dots,y_a,\mathsf{aux})$.

- E1. $\mathsf{Op}$ implies $\mathsf{Ext}(\mathsf{td},D)=y_j$.
- E2. Given $j$, the key $\mathsf{sel}$ can be told from a uniform one with advantage at most $\mathsf{lw}$.
- E3. An honest digest always satisfies $\mathsf{Op}$.

Section 1 and Lemma X′ of [the page on lattice digests](../recursion/lattice-digest-link.md) give an instance sized for up to 16 slots, in which $\mathsf{lw}$ is a sum of about 256 LWE terms.

### The reference string

The *reference string* holds $\mathsf{chainid}$, $\mathsf{ek}$, keys $`\mathsf{sel}_1,\dots,\mathsf{sel}_d`$ for the ranks, a $\mathsf{crs}$ for each type of proof and the $\rho$ of edit 3 below. Line tags add $\mathsf{Pol}$ and $\mathsf{Mx}$ (Lemma T). All are uniform, or come from $G$ at reserved domain tags by an *explainable* sampler ([Lu and Waters](https://eprint.iacr.org/2022/1227)), which lets a reduction program $G$ to give a string of its own. We take these inputs of $G$ to be fixed before the game, so the reduction sets their values at the start, against quantum queries too. Bounds are averages over the string, so a choice among many strings multiplies each term that depends on it by their number.

Lu and Waters let the explained coins be off by a statistical distance $1/K$, for time polynomial in $K$. Our bounds have no such term, since we take samplers that are explained exactly. Bit strings are read off directly, and residues modulo a prime come by rejection from a stream, whose accepted draws the reduction overwrites. The digest's keys are rounded from 64-bit words, which the reduction sets, and for them *uniform* means rounded from uniform words, as in Section 1 of the page on lattice digests. Any other sampler adds its distance from uniform and its error of explanation once to each bound.

We call a string *planted* if it was generated with secrets, as the reduction's is. Its maker can read witnesses and, with a planted $\rho$, forge proofs. Nobody holds such secrets for a string derived from $G$. Corollary O has no $G$, and so must trust its setup.

### The seal

The seal is the one proof from which we extract. It is an interactive oracle proof (IOP), compiled with Merkle trees and Fiat–Shamir after [Ben-Sasson, Chiesa and Spooner](https://eprint.iacr.org/2016/116), under a random oracle $G$. We make each round a single query that names all that came before. A table of the attacker's queries then spells out its transcripts.

**Seal (the IOP).** An IOP has a *format* $\varphi$ from a finite list, a statement $u$ and $\mu$ rounds. In round $i$ the prover sends an oracle $f_i$ and a clear message $m_i$, either of which may be empty, and gets a uniform bit string $c_i$ as its challenge. The format fixes $\mu$ and every length but that of $u$. The verifier $\mathcal V$ reads $u$, all $m_i$ and $c_i$, and the symbols at positions that these name. It has the format's fixed data in the clear.

We require round-by-round knowledge soundness. Let $`\tau_i=(\varphi,u,f_{\le i},m_{\le i},c_{\le i})`$. To every $`(\tau_{i-1},f_i,m_i)`$ is attached a set of *bad* challenges whose density is at most $\varepsilon$. On any accepted $`\tau_\mu`$ containing no bad $c_i$, a deterministic *decoder* $\mathsf{Dc}$ outputs a witness for $u$. This form follows from Definition 8.5 of [Chiesa, Manohar and Spooner](https://eprint.iacr.org/2019/834): declare a challenge bad when it leaves their doomed set even though their extractor fails, and let $\mathsf{Dc}$ run that extractor at every round and keep any output that is a witness. Grinding requires no separate rule. The nonce belongs to $m_i$, $\mathcal V$ rejects unless certain bits of $c_i$ are zero, and the bad set is a subset of those challenges.

**Seal (the compilation).** Inputs of $G$ parse uniquely, under four domain tags that are used nowhere else. Answers have one length, enough for any round, and an answer's *digest* is its first 256 bits.

- $(\mathsf{st},\varphi,u)$ has the digest $\sigma$.
- $(\mathsf{lf},i,\text{salt},\text{symbol})$ and $(\mathsf{nd},i,\text{height},d_0,d_1)$ are the leaves and nodes of a binary tree over $f_i$, whose shape $\varphi$ fixes. Its root is $`\mathsf{rt}_i`$, which is empty if $f_i$ is.
- $`(\mathsf{rd},i,\sigma,s_{i-1},\mathsf{rt}_i,m_i)`$ is the *round query*, with $s_0$ empty. Its answer has two disjoint fields, the digest $s_i$ and $c_i$.

A proof consists of the roots, messages, opened leaves and their paths. The verifier checks the lengths against $\varphi$ and makes these queries. It checks that each path leads from its leaf's position to its root, and runs $\mathcal V$.

In a table of queries and answers, a digest *points* to a query of the expected tag, round and height if exactly one such query has it. The *prefix* of a round query is the $`(\tau_{i-1},f_i,m_i)`$ that we read by following $`s_{i-1},\dots,s_1`$, $\sigma$ and the roots. A symbol reads as 0 if its path breaks or its leaf has the wrong lengths. There is no prefix if $\sigma$ or some $s_j$ points nowhere, or if the round queries met name different $\sigma$ or have the wrong lengths.

**Lemma (one-call format).** The compilation accepts an honest proof whenever $\mathcal V$ accepts the transcript. A query names at most $\mathsf{nn}=3$ digests, and verifying a proof takes $v\le 1+\mu+\sum_i(\text{symbols opened in }f_i)(1+\text{height of tree }i)$ queries. In any table:

1. The prefix of a query does not depend on that query's answer.
2. Adding a query whose digest no query names, and no other query has, changes no other query's prefix.
3. If the table holds the verifier's queries on an accepted proof, and no two queries share a digest, then the prefixes of that proof's round queries belong to one transcript on $(\varphi,u)$, which $\mathcal V$ accepts.

*Proof.* Completeness and the counts are read off the queries. For (1), pointers lead only to the round before, to the statement and down trees. For (2), reading looks up only named digests. For (3), go down from the last round query. Each digest that the verifier recomputed points to its own query, the only one with that digest. So the transcript read has the verifier's statement, messages, challenges and opened symbols, and the reading from a lower round is a part of it. ∎

**Lemma Q (extraction from seals).** Let a proof system be as in Seal, where $\mathcal V$, the bad sets and $\mathsf{Dc}$ make no query under the four tags. Let an attacker make $q$ queries to $G$ and output $n$ proofs, and put

```math
Q=q+nv,\qquad \beta=\varepsilon+(\mathsf{nn}+1)\,Q/2^{256}.
```

An extractor that simulates $G$ finds, in one run, a witness for every accepted proof, except with probability $\kappa=Q\beta$ if the queries are classical, and $`\kappa=8\,Q^2\beta+2nv/2^{256}`$ if they are quantum. Its time per proof, $t_X$, is that of one lookup for each node of the trees and one run of $\mathsf{Dc}$.

*Proof.* Fix $G$ under all other tags first, since it is independent there. Call a table *bad* if two queries share a digest, or if some round query has a prefix for which its $c_i$ is bad.

Take a table of fewer than $Q$ entries and a new query $z$. At most $(\mathsf{nn}+1)Q$ digests are named or taken. By (2), an answer with any other digest can only make the table bad at $z$ itself. By (1), at most a fraction $\varepsilon$ of the answers do that. So for all but a fraction $\beta$ of the answers, the table is bad with $z$ exactly if it is bad without. For classical queries, we sum over the $Q$ of them.

For quantum queries the table is [Zhandry](https://eprint.iacr.org/2018/276)'s compressed oracle, which records queries in superposition. Each query adds at most $\sqrt{8\beta}$ to the amplitude on bad tables. This is the quantum step of Lemma 3 on [the page on gap covers](lock-first-ledger.md), which [Lean proves](../../lean/recursion/ledger-registered-claims/) as `HashProofs.CompressedOracleModel.instability_bound`, for an oracle whose inputs share one set of values. We verify the proofs with classical queries and measure the table. By the third claim of that lemma it holds those queries, except with probability $2nv/2^{256}$. Lean proves this as `Alg.recorded`, and adds the two terms in `Alg.joint_bound`. [Don, Fehr, Majenz and Schaffner](https://eprint.iacr.org/2022/270) extract from Merkle commitments in this way.

If the table is not bad, (3) gives each accepted proof an accepted transcript with no bad challenge, and $\mathsf{Dc}$ finds a witness. ∎

From here on, the ledger's seal is the compilation of an IOP as in Seal for the relation of Close (Section 2), with one format for each size class of the list of groups that it covers. The IOP is fixed once the reference string is, and makes no query to $G$ under the four tags. Its $\varepsilon$, $t_X$ and $\kappa$ are those of Lemma Q.

An IOP of this kind exists. The tests of Close invoke no hash but the ledger's concrete ones, and treat the values of $G$ in the reference string as constants. Hence, for every statement $u$, a Boolean circuit with $u$ hard-wired checks the witness, and its size is bounded by the size class. The IOP of [our BLAKE3 wallet proof](../short-proofs/blake3-leaf-proof.md) works for any such circuit, and $\mathcal V$ constructs the circuit from $\varphi$ and $u$. Each wire is carried by one of the 63 words of a block that its bit constraints leave free, XORs become linear maps on words, and each AND gate or input bit uses up one product, with four products to a block. By Theorem 1 of that page, this IOP has bad sets and a decoder of the form above. By Lemma 6 there, the honest prover's final equation holds for every valid witness and all challenges. [Our computation](../../code/systems/one-proof-ledger/seal.out) finds shapes with $\varepsilon\le 2^{-132}$ for as many as $2^{50}$ blocks, with about 1 MB of openings. For A+0 and 910 groups, take 3,000 Keccak calls per group and the 384,000 products in $\mathrm{GF}(2^{128})$ of the unedited verifiers. Their AND gates fill $2^{37.7}$ blocks, and the openings take 590 kB. A merge proof in the clear form of Section 2 is checked by a pass over its keys, which we estimate at $2^{39}$ blocks at rank 5. This settles existence, not cost. A practical seal would be modeled on that of [the bounded-depth variant](../recursion/masked-wallet-aggregation.md), whose IOP, under that page's hypotheses, has bad sets of density $\varepsilon\le 2^{-132}$ and a decoder for the relation as it stood before our edits (Theorem 2 and Lemma 1 of that page), and is complete except on rare challenges (Theorem 4). Its parameters depend on the circuits. That page compiles it otherwise, with a round spread over several queries and a bound of its own in place of Lemma Q. It remains unresolved whether a seal is hiding under our compilation.

## 2. The ledger A+d

### Edits to the core

An approved payment can be proved again with another anchor or fee, as a new *version*, while its signed descriptors stay the same. A descriptor can therefore bind only part of $V$'s witness (§10).

- The *fixed part* $\mathsf{core}$ is the same in all versions. It holds the previous descriptor's opening $\mathsf{prev}$, then $`\gamma,\rho_j,\tau,g,e_{\max}`$, the group's bits and $`\kappa_{\mathsf{chg}},w,\mathsf{feemax}`$, and for each action its bits, $v$, $\mathsf{ak}$, $\theta$ and wires.
- The *varying part* $\mathsf{rest}$ holds the anchor's opening $(e',\mathsf{rt},\mathsf{hist},\mathsf{span})$, the paths, the ports, the bits that pick them, and the history proof $\pi_H$, padded.

Write $R=(\mathsf{ct},Z_0)$ for the wrapped key and the masked fixed part. We make seven edits.

1. *Descriptors bind $R$.* A descriptor becomes $A=H_r(\mathsf{Ai},\mathsf{dr})$, where $\mathsf{Ai}$ is the core's descriptor and $\mathsf{dr}=H_d(R)$, under two new domain tags. The checks [cell] and [link], the statement $S$ and the device, which is given $\mathsf{dr}$, open $\mathsf{Ai}$. The txid, the items of §10, the fee note's $\psi$, and the memo's pads, fillers and checks [92] and [97] read $A$, and $R$ reads no memo. The rider is $(\mathsf{Ai},R)$. A+0 can do without it, since its reduction finds $R$ in the wallet proof.
2. $\mathsf{chainid}$ is the value of $G$ on a tag, the network and the fixed parameters of §16.
3. *A simulation trapdoor*, after [Feige, Lapidot and Shamir](https://doi.org/10.1137/s0097539792230010). Each circuit also accepts any $r'$ with $\rho=\Gamma(r')$, where $\Gamma$ expands 256 bits to 768. Nobody generates such an $r'$, since $\rho$ is a public constant, and a uniform $\rho$ has one with probability at most $2^{-512}$. Whoever had one could forge proofs through this *trapdoor clause*, and so mint money. The unedited variant has no such clause.
4. Instances become long, and they and the seal's statement are as below.
5. A *plan*, the payment laid out for approval, keeps a salt for each group. A varying part holds only its own group's ports.
6. Line tags, if used, add a field to the body and a rule (Lemma T). The kind of encryption and its parameters are constants of the branch row. We write $\mathsf{par}$ for $\mathsf{chainid}$, the row and the circuit digest, which covers $\mathsf{ek}$, the wrap's set, $\mathsf{Pol}$, $\mathsf{Mx}$ and these parameters.
7. *Spread*, by which an account shares more than two signatures among several groups, is off if $d\ge 1$, where the reduction reaches only one $S$ proof. This is why $t\le 2$.

### Three types of proof

An *object* is a pair $o=(u,\pi)$ of an instance and a proof, and $\mathsf{ver}$ reads all of $u$. The check $\mathsf{Chk}(o)$ runs $\mathsf{ver}$ and some *side tests* on $u$, outside the object's own circuit. An object *lists* one or more *claims*, each a pair of a kind, $V$ or $S$, and a digest. A wallet proof has rank 0 and lists one claim, of its own kind. Each group's proofs also refer to the group before it, cyclically, whose values we mark with a minus sign.

**Type $V$.** The instance is $u=(X,\mathsf{an},\mathsf{Ai},\mathsf{Ai}^-,\mathsf{dr}^-,R,\mathsf{iv},Z_1)$. Here $\mathsf{an}$ is the anchor, and $X$ is the group's public data, the $X(0)$ of §10, which includes $A$ and $A^-$. The proof shows that $\mathsf{Wr}(\mathsf{ek},\mathsf{ct};k,\mathsf{rr})$ holds and that

```math
\mathsf{core}=Z_0\oplus\mathsf{St}(k,0),\qquad \mathsf{rest}=Z_1\oplus\mathsf{St}(k,\mathsf{iv})
```

satisfy §10, with [cell] on $\mathsf{Ai}$, [link] on $\mathsf{Ai}^-$, [anc] on $\mathsf{an}$, [cmF] on $A$, and $V_H(\mathsf{hist},\mathsf{ports};\pi_H)=1$ in place of the reads. The side tests are $A=H_r(\mathsf{Ai},H_d(R))$, on the $R$ of this instance, and $A^-=H_r(\mathsf{Ai}^-,\mathsf{dr}^-)$. The claim is $H_V(X)$.

**Type $S$.** For group $j$ the instance is $u=(A,j,\mathsf{txid},A^-,\mathsf{Ai},\mathsf{dr},\mathsf{Ai}^-,\mathsf{dr}^-,\mathsf{ct},\mathsf{iv},Z)$. The proof shows $\mathsf{Wr}$, for a key $k$ of its own, and that $Z\oplus\mathsf{St}(k,\mathsf{iv})$ is a witness for the $S$ of §10, signatures included, with [sOpen] on $\mathsf{Ai}$ and [63] on $\mathsf{Ai}^-$. The side tests are $A=H_r(\mathsf{Ai},\mathsf{dr})$ and $A^-=H_r(\mathsf{Ai}^-,\mathsf{dr}^-)$. The claim is $f_j=H_S(A,\mathsf{txid},\langle j\rangle,A^-)$.

**Type $N_r$,** the merge proof of rank $1\le r\le d$, has $a_r$ slots $y_j$, and $a_r$ is its arity. Rank 1 has separate slots for $V$ and for $S$, and there $a_1$ counts the slots of the kind in question. The instance is $u=(\mathsf{Ls},\mathsf{an},\mathsf{ct},Z)$, where $\mathsf{Ls}$ is its sorted list of claims, with the two kinds kept apart. For hiding, $\mathsf{Chk}$ requires $\mathsf{an}=0$ if there is no $V$ claim. The proof shows $\mathsf{Wr}$, and three things about $(\mathsf{map},D)=Z\oplus\mathsf{St}(k,0)$.

- $\mathsf{map}$ sends every claim of $\mathsf{Ls}$ to a slot, which at rank 1 must be a slot for the claim's kind.
- $D$ is a digest of the slots: $`\mathsf{Op}(\mathsf{sel}_r,D;y_1,y_2,\dots,\mathsf{aux})`$.
- $\mathsf{Has}(j)$ holds for every $j$. This says that if any claims map to $j$, then $y_j$ consists of a type of rank below $r$, an object $o$ of that type that passes $\mathsf{Chk}$ and lists those claims, and a path $\lambda$. If one of them is a $V$ claim, the anchor of $o$ is $\mathsf{an}$, or it is nonzero and $\lambda$ *lifts* it to $\mathsf{an}$, by showing it among the recent anchors under $\mathsf{an}$ ([liftAn], [liftIn]).

Slots are sized to hold the largest child. Where there are several size classes, each class is a type with a key specific to it, and Lemma 2's terms $`\mathsf{lw}_r`$ and $`\mathsf{CS}_r`$ then add up over the classes, as does $`\mathsf{lw}'_r`$ in Lemma 2′.

**The clear form.** Section 7 takes its sizes from the merge proof of [the page on lattice digests](../recursion/lattice-digest-link.md), which differs from ours in four respects. It has no wrap, and $D$ appears in the clear, though blinded. It stores $\mathsf{map}$ in a portion of $D$ that all the planted keys read. Before looking at the proof, its $\mathsf{ver}$ compresses $D$ into an SIS digest and hashes the remainder of $u$, and the parent recomputes both. Finally, one hash is computed over the keys and circuits of all types, with the result that a proof depends on the keys of the ranks above its own. We give it the trapdoor clause of edit 3. Lemma 2′ treats this form.

### Stamps

A *stamp* is the evidence for a list of bodies, as it travels toward a block. Here it holds their riders, one anchor $\mathsf{an}$, and a *bag* $(\mathsf{map},y_1,\dots,y_m)$, whose *members* $y_j$ are like the slots of a merge proof left in the open. It must meet the core's rules on anchors ([age], [idx] and [known]) and, with line tags, the validators' checks on each tag, all of which read only public data. It must also pass four tests.

1. $\mathsf{map}$ sends every group's $V$ and $S$ claims to members, of rank at most $d$.
2. $\mathsf{Has}(j)$ holds for every member.
3. Each rider opens its descriptor: $A=H_r(\mathsf{Ai},H_d(R))$.
4. With line tags, the riders of a bundle share one $`c^*`$ (Lemma T).

**Move.** A *stranger*, who shares no secret with any wallet, can take the union of two stamps, *cut* one down to a sublist, or lift it with new paths $\lambda$. It may also replace up to $a_r$ members of rank below $r$ by one object of type $N_r$, and only this needs a new proof.

**Close.** The block prover replaces riders and bag by a seal, masked so as to hide them. The statement is $\mathsf{an}$, the values $(H_V(X),f_j,A)$ of each group, and the boundaries of the bundles. The witness is the riders and a bag that pass the four tests. The number of claims fixes how many members the seal has slots for.

## 3. Soundness

### The games

In the supply game, **Sup**, the attacker $\mathcal A$ outputs an accepted chain from genesis, and *opens* some notes by writing them out with their keys. It wins if the distinct opened notes that are leaves of the note tree, and have shown no nullifier, are worth more than the pool holds. That is the value minted, less the public outflow $\sum(\mathsf{vbal}+\mathsf{fee})$.

In the theft games $\mathcal A$ also sends requests to devices, and corrupts them. An account has a list of keys, whose positions we call *seats*. A seat is *lost* unless its keys come from an uncorrupted device and stay secret (Section 2 of [the end-to-end analysis](recursive-design-end-to-end.md)). The attacker names an opened note, the account and the blinder $\beta$ behind its address, and a mined nullifier of the note. It wins **Aut-a** if fewer than $\max(1,t)$ seats are lost or had a *run*, in which their device signed the txid of the bundle that shows this nullifier. In **Aut-b** the note must be a leaf, and a run counts only if its request listed the note as a spend.

### Carrying a claim down

A proof is caught out when its own instance decrypts to something invalid.

**Lemma 1 (guilt).** For each type of proof, let $L$ be the language of its circuit without the trapdoor clause. The setup draws $\mathsf{ek}$ from $\mathsf{KG}$ and, for $N_r$, a slot $j$ and $`\mathsf{sel}_r`$ from $\mathsf{SG}(j)$, with one setup for each kind of slot at rank 1. The rest of the string, for this type and those below it, is uniform, and $\mathsf{gk}$ holds the circuit and the generators' randomness. Decrypt an instance with $k=\mathsf{Dec}(\mathsf{dk},\mathsf{ct})$, and call it *guilty* if

- for $V$ or $S$, the plaintext fails the type's form of §10;
- for $N_r$, $\mathsf{map}$ is malformed, or $\mathsf{Has}(j)$ fails on $y_j=\mathsf{Ext}(\mathsf{td},D)$.

A guilty instance lies outside $L$, so guilt can serve as $R^{\mathrm{guilt}}$. For the whole circuit, $\mathsf{CS}\le\mathsf{SND}+2^{-512}$.

*Proof.* The relation recomputes the keys from the randomness. By W1 and E1, any witness would have exactly the values that we decoded. The trapdoor clause adds nothing to $L$ unless $\rho$ has a preimage. ∎

The ledger needs one thing from merging. When an accepted object lists a claim, the reduction should have a fair probability of getting an accepted wallet proof of that claim. We name this property, so that other schemes, such as [merging at fixed size](../recursion/capped-fixed-size-merging.md), can take the place of ranks.

Write $`\mathsf{anchor}_\ell`$ for the anchor of a chain's first $\ell$ blocks, and $\mathsf{ep}(\ell)$ for its epoch. Given a chain and a length $`\ell^*`$, an object is *good* for a claim $w$ if it passes $\mathsf{Chk}$, lists $w$ and, when $w$ is a $V$ claim, has some $`\mathsf{anchor}_\ell`$ with $`\ell\le\ell^*`$ as its anchor.

**Definition (carrier).** A *carrier* builds objects, with their $\mathsf{Chk}$, claims and anchors, over the wallet proofs. It has keys of its own in the reference string. Its algorithm $\mathsf{Plant}$ generates them with a trapdoor $\mathsf{td}$, given a kind of claim and the wallet proofs' string, in which $\mathsf{ek}$ comes from $\mathsf{KG}$ and the rest is uniform.

Take any efficient experiment, classical or quantum, that gets the whole string and $\mathsf{dk}$, and may hold signing oracles and the table of queries to $G$. It outputs a chain, $`\ell^*`$, a claim $w$ of that kind and an object, and applies a *test* to the chain, $w$ and data of its own. Let $p$ be the probability, when the carrier's keys are uniform, that the test passes and the object is good for $w$. Let $p'$ be the same for one run with planted keys, and for the wallet proof that the carrier then extracts with $\mathsf{td}$ and $\mathsf{dk}$. The carrier has loss $W$ and error $\mathsf{ce}$ if

```math
p\le\mathsf{ce}+Wp'.
```

**Lemma 2 (ranks carry).** Put $W_r=a_d\cdots a_r$. The ranks of Section 2 are a carrier, with $W=W_1$ and

```math
\mathsf{ce}=\sum_{r=1}^{d}W_r\,(\mathsf{lw}_r+\mathsf{CS}_r+\mathsf{Brk}).
```

*Proof.* We plant the keys from the top down. With those above rank $r$ planted, let $p_r$ be the probability that the test passes and we have reached a good object $o$ of rank at most $r$. So $p_d=p$ and $p_0=p'$.

If $o$ has rank $r$ and its decrypted $\mathsf{map}$ is well formed, let $J=\mathsf{map}(w)$, and otherwise let $J$ be the first slot. Draw a slot $j$ uniformly. Our event occurs together with $J=j$ with probability $p_r/a_r$. Deciding this takes $\mathsf{dk}$ but no trapdoor for $`\mathsf{sel}_r`$, so we can aim that key at $j$ for a cost of $`\mathsf{lw}_r`$.

If $o$ has rank below $r$, we keep it. If it is guilty, we win $`\mathsf{CS}_r`$, having made the higher keys and circuits ourselves. Otherwise $\mathsf{Has}(j)$ gives an accepted object of lower rank that lists $w$. Its anchor may have been lifted, by opening a true anchor and climbing to it from a nonzero value. Unless this meets the true tree in a collision or a preimage of 0, it starts at an earlier anchor of the chain. So $`p_r\le a_r(\mathsf{lw}_r+\mathsf{CS}_r+\mathsf{Brk}+p_{r-1})`$. ∎

In the clear form, key generation for the digest proceeds in two stages. The generator $`\mathsf{SG}_0`$ returns a key together with a trapdoor $`\mathsf{td}_0`$ for the map, and $\mathsf{SG}(j)$ returns $`\mathsf{td}_0`$ along with $\mathsf{td}$. The relation $\mathsf{Op}$ has $\mathsf{map}$ as an additional input.

- E1′. Under a key from either generator, $\mathsf{Op}$ implies $`\mathsf{Ext}_0(\mathsf{td}_0,D)=\mathsf{map}`$. Under a key from $\mathsf{SG}(j)$, E1 holds too.
- E2′. A key from $`\mathsf{SG}_0`$ can be told from a uniform one with advantage at most $\mathsf{lw}'$. Given $j$ and $`\mathsf{td}_0`$, a key from $\mathsf{SG}(j)$ can be told from one from $`\mathsf{SG}_0`$ with advantage at most $\mathsf{lw}$.

Both properties hold for the digest of that page. Define $`\mathsf{SG}_0`$ so that the map's rows are LWE samples and all other rows are uniform. Each generator resamples a map row, and only that row, whenever the row misses the bound of Lemma X′ on that page. A map row has a separate secret and involves no other row's secret, which lets the proof of that lemma, run on this row by itself, decode it regardless of the other rows. This independence also lets a reduction that is handed the other rows generate the map's rows itself. Hence $\mathsf{lw}'$ consists of one LWE term per map row plus the probability of resampling, and $\mathsf{lw}$ is built the same way from the other rows.

**Lemma 2′ (the clear form).** Let the merge proofs have the clear form, with instance $u=(\mathsf{Ls},\mathsf{an},D)$, and let their circuits express $N_r$ with $\mathsf{map}$ as an input of $\mathsf{Op}$. For each type of proof, let the setup of CS also draw the keys of all higher ranks from $\mathsf{SG}$, at uniform slots, with one setup for each kind of slot at rank 1. Call an instance of $N_r$ guilty if $D$ has the wrong length or padding, if $`\mathsf{map}=\mathsf{Ext}_0(\mathsf{td}_0,D)`$ is malformed, or if $\mathsf{Has}(j)$ fails on $y_j=\mathsf{Ext}(\mathsf{td},D)$. Then Lemma 1 holds, and the ranks are a carrier with $W=W_1$ and

```math
\mathsf{ce}=\sum_{r=1}^{d}\big[W_r\,(\mathsf{lw}_r+\mathsf{CS}_r+\mathsf{Brk})+W_{r+1}\,\mathsf{lw}'_r\big],\qquad W_{d+1}=1.
```

*Proof.* By E1′, any witness has the map and the slot $y_j$ that we decoded, so a guilty instance lies outside $L$. For the carrier, follow the proof of Lemma 2, with one more step at each rank. The event of $p_r$ is decided without a trapdoor for $`\mathsf{sel}_r`$, so we first draw that key from $`\mathsf{SG}_0`$, for a cost of $`\mathsf{lw}'_r`$. Now $`\mathsf{td}_0`$ gives $J$, and by E2′ we can aim at $j$ for a cost of $`\mathsf{lw}_r`$. When we meet a guilty object of rank $r$, the keys above it are planted at uniform slots and those below are uniform, as in the setup of $`\mathsf{CS}_r`$. So $`p_r\le\mathsf{lw}'_r+a_r(\mathsf{lw}_r+\mathsf{CS}_r+\mathsf{Brk}+p_{r-1})`$. ∎

The circuits of the wallet proofs now refer to the carrier's keys. In this case $\mathsf{Plant}$ uses no part of the wallet proofs' string, so we run it first and interpret the definition of a carrier with that ordering. Theorem U then holds without change, because it uses $`\mathsf{CS}_V`$ and $`\mathsf{CS}_S`$ only after every rank has been planted, which matches their setup in Lemma 2′. In this form CS belongs jointly to the proof, the SIS digest and the hash of the rest of $u$, and therefore includes the hardness of SIS and of finding a collision. That the circuits express $N_r$ is Assumption (rows) together with Lemma C of that page.

### From riders to witnesses

A *$`V`$ witness* of group $j$ is a tuple $(\mathsf{Ai},R,\mathsf{Ai}^-,\mathsf{dr}^-)$ that opens the descriptors $A_j$ and $`A_{j-1}`$ as in the side tests, with a witness for the $V$ of §10 at the stamp's anchor, after lifts. The checks are read as in Section 2, except that the history proof is replaced by the reads themselves, in any number (§13). An *$`S`$ witness* is likewise a tuple $(\mathsf{Ai},\mathsf{dr},\mathsf{Ai}^-,\mathsf{dr}^-)$ with a witness for $S$. The trapdoor clause counts for neither. A bundle is *$`V`$-witnessed* if each of its groups has a $V$ witness. So is a chain of such bundles that passes, from the empty state, the rules of §12 that lie outside the circuits.

A rider stores nothing but the fixed part of a witness. The varying part, by contrast, is made of paths in public trees, so the reduction can compute it, or see precisely why it cannot.

**Lemma 3 (completion).** Take an accepted chain, with any unmined stamps that meet the rules on anchors at its end, riders that open its descriptors, and their keys $k$. For a group of epoch $e$, stamped at $`\mathsf{anchor}_{\ell^*}`$, decrypt $\mathsf{core}$, and let $\ell_0$ be the last $`\ell\le\ell^*`$ with $\mathsf{ep}(\ell)=e$, which exists by [idx]. The group is *faulty* in three cases.

- F1. A check that reads only $X$, $\mathsf{Ai}$, $\mathsf{Ai}^-$ and $\mathsf{core}$ fails, with $e$ in place of $e'$.
- F2. The commitment $\mathsf{cm}$ of a spent note is not a leaf under $`\mathsf{anchor}_{\ell_0}`$.
- F3. Its last such leaf is of epoch $b_0$, and for some $`b_0\le f<e`$ the note's nullifier $`\mathsf{nf}_f`$ lies in $`F_f\cup\{0,2^{256}-1\}`$.

(a) If no group is faulty, the chain is $V$-witnessed. (b) A wallet proof that is good for a faulty group's $V$ claim is guilty, or gives a win in Brk or DEL.

*Proof.* (a) Take the true opening of $`\mathsf{anchor}_{\ell_0}`$, the true paths and reads, and one port for each spend, with $\mathsf{lo}=b_0$. The bounds of §16 on ports and on the depth of a read make room for them. The lift to $`\ell^*`$ exists because $`\mathsf{ep}(\ell^*)\le e+1`$, by [age].

(b) Barring a collision, the proof has type $V$ and this group's $X$, $\mathsf{Ai}$, $\mathsf{Ai}^-$ and $R$. If it is not guilty, its plaintext satisfies §10 with this very $\mathsf{core}$, which excludes F1. By [anc] and [xe] it holds the true opening of an $`\mathsf{anchor}_\ell`$ of epoch $e$, so $\ell\le\ell_0$ and $\mathsf{hist}$ is the true one. By [path], $\mathsf{cm}$ is a leaf there, of an epoch $b\le b_0$, which excludes F2. Under F3 we have $`b\le f<e`$, so a used port has this note's $\mathsf{ka}$ and $\mathsf{lo}\le f$. Then $M_H$ rejects an input that $V_H$ accepts. ∎

### The specification's theorems survive the edits

Given witnesses, the specification proves that bundles balance, nothing is spent twice and value is conserved (Theorem 1), that nobody can burn a note or block a bundle without spending its input (Theorem 2), and that spends are signed and cannot be altered (Theorem 3). We have put one more hash around each descriptor, and have $S$ witnesses only for chosen groups. Neither does any harm.

Fix any $\mathsf{chainid}$ and one branch row, with parameters as in the specification's Appendix D and no virtual actions, whose $S$ is the quorum or spread of §15 on the signing keys. As there, $r$ now counts the signatures that one $S$ checks, two in our variant. In [dCell] the device recomputes $`\mathsf{Ai}_j`$ and tests $`A_j=H_r(\mathsf{Ai}_j,\mathsf{dr}_j)`$. A statement holds *up to a collision* if it holds unless the hash calls that check it win Brk, our new domain tags included.

**Lemma (edited core).** Up to a collision:

(a) Theorems 1 and 2 of the specification hold on $V$-witnessed chains, and the unmined bundle $Y$ of 2(b) needs only $V$ witnesses.

(b) $V$-witnessed bundles with one txid, on any forks, agree in their *effecting data* (what the txid hashes), in each $`(\mathsf{Ai}_j,R_j)`$, and in inputs, outputs and $`(\kappa_{\mathsf{chg}},w,\mathsf{feemax})`$. They can differ only in $e$, the values that actions publish, the fee, $`\mathsf{cm}_{\mathsf{chg}}`$ and any line tag.

(c) Let group $j$ of a bundle have $A_j=H_r(\mathsf{Ai},\mathsf{dr})$ and a fixed part that meets [cell], [g0] and [g1], with $e$ for $e'$. Let one of its actions show a nullifier of a note $(\mathsf{pk},v,\psi,\mathsf{rcm})$, opened with its nullifier key $\mathsf{nk}$, its $\beta$, and the keys and threshold of its account $\mathsf{avk}$.

- That action spends $(\mathsf{pk},v',\psi,\mathsf{rcm})$ for some $v'$, since a nullifier fixes all of a note but its value.
- An $S$ witness of group $j$ holds signatures from $\max(1,t)$ distinct seats of the account on one message $`H_{\mathsf{msg}}(\mathsf{txid},\langle\mathsf{lo},\mathsf{hi}\rangle)`$, with $`\mathsf{lo}\le j<\mathsf{hi}`$. If spread is on and $t>r$, this takes $S$ witnesses of all the bundle's groups.
- Every device run that signs this txid, with a range that includes $j$, ran under $\mathsf{avk}$ on the bundle's effecting data and listed $(\mathsf{pk},v',\psi,\mathsf{rcm})$ as a spend. If the groups of its range have $V$ witnesses, it held their true actions.

(d) If the bundle of (c) lies in a $V$-witnessed chain on which the note is a leaf, then $v'=v$. So Theorem 3(a) of the specification holds on $V$-witnessed chains whose groups have $S$ witnesses.

*Proof.* We use the specification's notation, and may assume that a hash value fixes its domain tag and arguments. So every witness, fixed part or device run that opens $A_j$ holds the same $`\mathsf{Ai}_j`$, and all $V$ witnesses of the group hold the same $R_j$. As a descriptor of the core, $`\mathsf{Ai}_j`$ fixes all that the specification's proofs read off a descriptor, and the txid still fixes the effecting data, every $A_j$ included. The other edits change a constant, the form of instances or what provers keep, add refusals, or change values that no step below opens.

(a) In the proof of Theorem 1, part (b) and the window lemma read no descriptor, no $S$ witness and no bound on the reads. Part (a) and the step *Every group has a ground* need neighboring groups to open a descriptor alike, which we have just seen. In the step on equal nonces, $\psi$ is now a value of $`H_{\mathsf{pad}}`$, $`H_{\mathsf{mint}}`$ or, for a fee note, $H_r$, and these tags differ. Equal values of $H_r$ give equal $\mathsf{Ai}$, and so a common ground, as do equal txids through $A_0$. The induction uses only these facts, [nodup], [cmF] and the freshness of transparent ids.

In Theorem 2, equal published values are of one kind. Equal nullifiers give one $\psi$. The notes concerned were all made on the chain, by 1(b), by the leaf's tag in 2(a), and by the argument of 1(b) at the anchor of $Y$. By 1(d) they are one note. Equal commitments or pads of outputs give a common ground, which is a note that both bundles spend or a transparent input that both use.

(b) The txid fixes each $A_j$, and so the kind and commitment of each action. The body has no fields but those listed.

(c) An output shows values of $`H_{\mathsf{cm}}`$ and $`H_{\mathsf{pad}}`$, so the action is a spend, and its nullifier fixes $\mathsf{nk}$, $\mathsf{ak}$, $\mathsf{rcm}$, $\psi$ and $\mathsf{pk}$. The fixed part and the $S$ witness open the same $`\mathsf{Ai}_j`$, so the witness has this $`\mathsf{ak}=H_{\mathsf{ak}}(\mathsf{avk},\beta)`$, and its account is $\mathsf{avk}$. Then [57] gives the true threshold, and [58] the true key of each seat. If $t\le r$, as [60] forces when spread is off, [59] gives $\max(1,t)$ distinct seats. If $t>r$, then [63] of each group and [sOpen] of the one before open the same $\mathsf{Ai}$. So the account, and by [62] the range, index and bound, pass around the bundle as in the proof of Theorem 3.

A run that signs has this txid, so these effecting data, and by [dCell] it recomputed $`\mathsf{Ai}_j`$. It therefore has the same kind, commitment and $\mathsf{ak}$ at this action, which fixes the note and the account, while [dTmp] bars a one-time key. The same comparison applies at each action of its range.

(d) The group's $V$ witness spends the same commitment as the fixed part. That and the leaf are notes made with one $\psi$, so they are equal by 1(d). Finally, a note that is spent on such a chain is a leaf by 1(b) and shows a nullifier by [g0], so (c) applies to it. ∎

### The main theorem

**Theorem U (supply integrity and spend authority).** Grant the assumptions of Section 1, and for (ii) and (iii) the setting of Lemma (edited core). Take any carrier, with $W$ and $\mathsf{ce}$ the larger of their values for the two kinds of claim, and any attacker with $q$ classical or quantum queries to $G$.

(i) With $\mathsf{ek}$ planted, one run gives $V$ witnesses for all groups of all the accepted chains and unmined stamps that $\mathcal A$ outputs, except with probability

```math
e_V=\kappa+\mathsf{Brk}+\mathsf{ce}+W(\mathsf{CS}_V+\mathsf{DEL}+\mathsf{Brk}).
```

(ii) Sup is won with probability at most $`\mathsf{lw}_0+e_V+\mathsf{Brk}`$. The same bound holds for any event that can be decided without $\mathsf{dk}$, and that is excluded on $V$-witnessed chains by Theorem 1, 2 or 3(b) of the specification, or by the clauses of 3(a) on device runs.

(iii) Let $t\le 2$, or $d=0$. Then

```math
\text{Aut-a}\le\mathsf{lw}_0+\kappa+\mathsf{Brk}+2\,\mathsf{ce}+W(\mathsf{CS}_V+\mathsf{CS}_S+2\,\mathsf{Brk}+\mathsf{EUF}),
```

```math
\text{Aut-b}\le\mathsf{lw}_0+e_V+\mathsf{Brk}+\mathsf{ce}+W(\mathsf{CS}_S+\mathsf{Brk}+\mathsf{EUF}).
```

The first bound extracts from only one seal. It also holds if a run counts only when its request listed the note as a spend, with some value $v'$.

*Proof.* (i) By Lemma Q each seal gives up its riders and bag. Let the carrier's test be that the chain is accepted, the riders open their descriptors, and $w$ is the $V$ claim of the first faulty group. The member that $w$ maps to is good for it, unless its lift wins Brk. The carrier turns that member into a wallet proof, and Lemma 3(b) applies. If no group is faulty, Lemma 3(a) gives the witnesses.

(ii) As the event does not need $\mathsf{dk}$, planting $\mathsf{ek}$ costs $`\mathsf{lw}_0`$. Now apply (i) and Lemma (edited core). In Sup, an opened leaf is by its domain tag a note made with that value, and a spend would have shown its nullifier. So Theorem 1(f) bounds the sum.

(iii) Plant $\mathsf{ek}$. The mined nullifier points to a group $j$. If its bundle has a fault F1, argue as in (i), where DEL is then not needed. Otherwise part (c) of Lemma (edited core) applies, and for Aut-b, at the cost $e_V$, so does part (d). Carry $f_j$ down to an $S$ proof, which has the same $\mathsf{Ai}$. If it is not guilty, it decrypts to signatures from $\max(1,t)$ true seats. One of these is neither lost nor was asked to sign, so we have a forgery. With $d=0$ we can read all the bundle's $S$ proofs at once, as spread requires.

Real signers cause no difficulty, since nothing is rewound. The reduction to EUF forwards signing requests, and the other reductions hold all the seeds. ∎

**Running times.** The term $`\mathsf{lw}_0`$ is taken at the attacker's own time $T$ plus the time to decide the event, with $G$ simulated. For quantum queries this takes a PRF that is secure against them, and each bound with $`\mathsf{lw}_0`$ then gains a term $`2\,\mathsf{PRF}`$, one under the uniform $\mathsf{ek}$ and one under the planted. The compressed oracle simulates $G$ perfectly, so this term goes if we take $`\mathsf{lw}_0`$ at the time $T'$ below.

The other terms are taken at that time $T'$, in which the reduction runs $\mathcal A$ while recording its queries. Up to logarithmic factors, recording costs $Q$ classically, and $Q^2$ for quantum queries, or $Q$ with quantum random-access memory. To this add $`n\,t_X`$ for the seals, a replay of the chain, one decryption per group, and one hash call per epoch for each spend and each opened leaf. We allow $2^{55}$ of these calls, where a chain of $2^{24}$ blocks, or 40 years, needs at most $2^{52}$.

The ideal oracle can go altogether, if we give up the seal and put its witness on chain.

**Corollary O (no oracle).** Let there be no line tags, let a trusted setup supply a uniform reference string, and let the domain tags include the fixed parameters. Let each block carry its stamp in place of a seal, and let validators run the stamp's tests. Then Theorem U holds with $\kappa=0$, and with no recording or $t_X$ in $T'$. So does Theorem H below.

*Proof.* The reduction reads the riders and the bag off the chain. ∎

With five ranks, this means at least 8,000 bytes per group on chain, or 7.3 MB for a block of 910 groups, compared with the limit of $2^{21}$ bytes set in §16. With no merging, it means at least 401 kB per group. Validators check an object of rank 5 by a pass over [395 MB of keys](../../code/recursion/local-merge-verifier/cost.out). The riders remain on chain as well, so each spender's encrypted $\mathsf{nk}$ is available to every later reader. In that case [retroactive privacy](../../goals.md#r19) depends on that encryption, and on the setup not having planted its key.

### Line tags

Can the reduction learn a wallet's key with no public-key encryption? Let the key $k$ be the slope of a secret line $z=a+xk$. One point on the line says nothing about $k$, and two give it away. We ask the wallet to publish a point whose hash under $G$ is small. To find one it will almost surely hash others, and the reduction, which sees these queries, reads off the slope. This is [Fischlin](https://doi.org/10.1007/11535218_10)'s technique for extraction without rewinding. We use $\mathsf{nl}$ parallel lines, so that a wallet would have to be lucky at its first try on them all.

Values lie in $\mathrm{GF}(2^{256})$, each with one encoding. A fixed map $\Gamma_2$ expands any $y$ to a pair $(y_0,y_1)$, and $F'$ is a keyed function. The reference string has a uniform polynomial $\mathsf{Pol}$ of degree below $\mathsf{tl}$, and a uniform $768\times 256$ bit matrix $\mathsf{Mx}$. The value $`\mathsf{Link}(y)=\Gamma(y_1)+\mathsf{Mx}\,y_0`$ commits to $y_0$. For each bundle, with first descriptor $A_0$, the wallet takes a seed $\mathsf{sd}$ and a nonce $\nu$, and computes

```math
(\mathsf{ka}_0,\eta)=\Gamma_2(\mathsf{sd}),\quad (k,k')=\Gamma_2(\mathsf{ka}_0),\quad \mathsf{com}=\eta+\mathsf{Pol}(\mathsf{ka}_0),\quad a_i=F'(k';P,i),
```

where $P=(\mathsf{par},A_0,\mathsf{com},\nu)$. The queries below have fixed lengths and two domain tags of their own. A query *passes* if its answer is below a threshold, which has probability $\mathsf{th}$.

1. The body gains the line tag $`\mathsf{tg}=(\mathsf{com},\nu,(x_i,z_i)_{i\le\mathsf{nl}})`$, which is hashed into the id of the version (wtxid) but not signed. Validators check that $`0<x_i<32/\mathsf{th}`$, and that $G(P)$ and every $G(P,i,x_i,z_i)$ pass. A seed *fits* the tag if it gives $\mathsf{com}$ and every $z_i=a_i+x_ik$.
2. Group $j$ has a secret $s_j$. Its $R$ is $`(c^*,c_j,e_j,Z_0)`$, where $e_j=s_j+F'(k_0;V,j)$, and $`\mathsf{dr}=H_d(c^*,c_j,e_j,H(Z_0))`$, which is how we now read $H_d(R)$.
3. In place of $\mathsf{Wr}$, the proof $V$ shows that $c_j=\mathsf{Link}(s_j)$, and masks under the key $`(s_j)_0`$.
4. The claim and instance of $S$ gain $\mathsf{tg}$ and $A_0$. The instance also gains the four inputs of $\mathsf{dr}$, which a side test checks. The proof shows that some seed fits the tag, that $`c^*=\mathsf{Link}(k)`$, and that $c_j=\mathsf{Link}(e_j+F'(k_0;V,j))$. It masks under the key $F'(k_0;S,j)$.

To decrypt, the reduction turns each recorded query $(P,i,x,z)$ with $x\ne x_i$ into a *candidate* $(z-z_i)/(x-x_i)$, and keeps one whose $\mathsf{Link}$ is $`c^*`$.

**Lemma T (line tags).** Let there be $Q$ classical queries to $G$, counting those of validators and honest wallets.

(a) Except with probability $e_a=2^{256}/\mathsf{tl}!+2^{-256}$ over the string, each $\mathsf{com}$ comes from fewer than $\mathsf{tl}$ values of $`\mathsf{ka}_0`$, and $\mathsf{Link}(y)$ determines $y_0$.

(b) For such a string, and in any running time, the probability that some tag passes and fits a seed whose $k$ is not a candidate is at most $`e_T=\mathsf{tl}\,Q\,\mathsf{th}^{\mathsf{nl}+1}`$.

(c) Theorem U holds for line tags, with $\mathsf{SND}+e_a+2^{-512}$ in place of $`\mathsf{CS}_V`$ and $`\mathsf{CS}_S`$, and a further term $`\mathsf{ce}+W(\mathsf{SND}_S+e_T+e_a+2^{-512}+\mathsf{Brk})`$. With $d=0$ the term $`\mathsf{lw}_0`$ drops out, and (i) holds with nothing planted.

*Proof.* (a) Any $\mathsf{tl}$ seeds with distinct $`\mathsf{ka}_0`$ all give a chosen $\mathsf{com}$ with probability $`2^{-256\,\mathsf{tl}}`$. There are at most $`2^{256\,\mathsf{tl}}/\mathsf{tl}!`$ such sets, and $2^{256}$ values. Each of at most $2^{512}$ pairs with different $y_0$ collides under $\mathsf{Link}$ with probability $2^{-768}$.

(b) Fix a position in the lists of (a). Each $P$ then determines its lines, and has its own entries in the table. In the event, $G(P)$ passes and so does the first query on every line.

(c) Add a fault F0, that no candidate is kept or that the equation for $c_j$ in rule 4 fails. Carry that group's $S$ claim down. If the instance is in $L$, then by (a) and (b) its $k$ is a candidate with our $k_0$, which excludes F0. We ask about $L$ only after the last key is planted, so no hybrid has to decide it. Without F0 we know every masking key, and by (a) every witness uses these keys, which is what W1 gave us. ∎

Our parameters are $\mathsf{tl}=80$ and $\mathsf{th}^{\mathsf{nl}+1}=2^{-139}/W$, and $\nu$ is made of 13 freshly sampled bytes and a counter below $32/\mathsf{th}$. These choices yield $e_a=2^{-138.8}$ and $`We_T=2^{-132.7}Q`$. A wallet makes approximately $(\mathsf{nl}+1)/\mathsf{th}$ queries. For $W=1$, seven lines [occupy 292 bytes and require 1.4 million queries](../../code/systems/one-proof-ledger/price.out). Six occupy 259 bytes and require 6.6 million, and eight occupy 325 bytes and require 0.4 million.

Line tags stay on chain, and a second point on one line would reveal $k$ to anyone. So the wallet must take the least counter and $x_i$ that pass, and compute them twice in case a fault skips one. No validator can check this. Whoever searches for the points or proves $S$ can read all the bundle's fixed parts, so the wallet does not delegate these jobs. We expect that a prover with quantum queries could evade the reading at these parameters.

## 4. Hiding

The encrypted witnesses must not leak. A proof is *witness indistinguishable* (WI) if it hides which witness was used. With $\rho$ planted, the trapdoor clause gives every instance a witness that says nothing, so a simulator can prove statements about random ciphertexts.

$\Pi$ is assumed to be WI on every instance, with error $`e_{\mathsf{wi}}`$. For other circuits, this property has been established for [a wallet proof](../zero-knowledge/masked-proof-hiding.md) and [a merge proof](../zero-knowledge/proof-cycle-node-hiding.md), with truly random coins and under additional hypotheses. In addition, $\mathsf{St}$ and $F'$ are taken to be PRFs, and $\Gamma$ and $\Gamma_2$ PRGs. The wraps rely on W3, and the line tags on an ideal $G$.

Theorem H below is for merge proofs with a wrap. In the clear form, WI is Corollary W of [the lattice-digest page](../recursion/lattice-digest-link.md), again for truly random coins and under hypotheses on the circuits and provers, and Lemma Hide there takes the place of W3. Given Lemma C there, which rests on Assumption (rows), Theorem C2 of [the lemmas on dithering](../recursion/sampling-folding-encoding-lemmas.md) joins the two, so that objects with the same type, list and anchor have nearly the same distribution.

All versions of a payment must have the same rider, so its randomness is derived from the plan. Each value below has its own label. The salts are secret 256-bit values that lie outside the fixed parts, and $\mathsf{hk}$ and $\mathsf{hp}$ are the host's keys of §1.

| Value | Derivation | Stored |
|-|-|-|
| $(k,\mathsf{rr})$ of $V$, or $s_j$ | $`\mathsf{PRF}(\mathsf{salt}_j;\mathsf{par},j,\mathsf{core}_j,\text{attempt})`$ | only the salt, in the plan |
| $\mathsf{sd}$ | $\mathsf{PRF}(\mathsf{hk};\mathsf{par},\text{salts},\text{all fixed parts})$ | only $`c^*`$ and $e_j$, in the plan |
| $\nu$ | $\mathsf{PRF}(\text{fresh bits},\mathsf{hp};\mathsf{par},\text{build},A_0,\mathsf{com})$ | in $\mathsf{tg}$, which is kept with $S$ and never recomputed |
| $\mathsf{iv}$ (256 bits, nonzero), provers' randomness, wrapped keys of $S$ and $N_r$ | $\mathsf{PRF}(\text{256 fresh bits},\mathsf{hp}\text{ or own key};\text{type},\mathsf{par},\text{build},\text{clear fields},\text{witness})$ | never |

Without $\mathsf{par}$, a group kept across an upgrade would wrap the same $(k,\mathsf{rr})$ twice.

The reference string comes from the simulator, which either programs $G$ as in Section 1 or replaces the setup. The simulator's input is an object's type and clear fields. It samples $\mathsf{ct}$ from the W3 distribution and the masked parts uniformly at random, then proves using the trapdoor clause. The rider and $\mathsf{com}$ come first. They are sampled once per plan, and the rider keeps its true $\mathsf{Ai}$. From the sampled values the wallet then computes, as in the real ledger, the descriptors, the txid and the other clear fields that read $A$. A line tag takes its lines from the simulator's own seed.

**Theorem H (hiding).** Take $n$ honest objects whose keys stay hidden, made from any accepted inputs, even ones that the viewer made or holds. Unless a prover stops, they can be told from simulated ones with advantage at most

```math
\mathsf{PRG}+\mathsf{Brk}+n\,(e_{\mathsf{wi}}+2\,\mathsf{PRF})+e_W+n^2\,2^{-256},
```

with one more $\mathsf{PRF}$ for each $V$ object. With line tags, on bundles of $c$ groups, $e_W$ counts only the merge proofs' wraps, and we add

```math
n\big((4+2c)\,\mathsf{PRG}+4\,\mathsf{PRF}\big)+2\sqrt{(q+1)\,n\,\mathsf{OW}}+4(q+1)2^{-128}+n^2\,2^{-256}.
```

Here the viewer's $q$ queries may be quantum, and $\mathsf{OW}$ is the probability of inverting $\Gamma_2$ in time $T'$, which here also counts making the $n$ objects. The terms PRG, PRF, Brk and $`e_{\mathsf{wi}}`$ are taken at $T'$ too.

Generic quantum search puts $\mathsf{OW}$ near $`T'^2/2^{256}`$. Take $n=2^{35}$, the wallet proofs of $2^{24}$ blocks of 910 groups. With quantum random-access memory, $T'$ is close to $q$, and the term with the square root [reaches $1/2$](../../code/systems/one-proof-ledger/price.out) at about $q=2^{72}$. Without it, as in Section 7, $T'$ is close to $q$ times the classical queries of honest wallets. With seven lines and $W=1$ these number $2^{54}$, and the figure is $2^{36}$.

*Proof sketch.* Plant $\rho$, make the derived randomness uniform, and use WI to switch every proof to the trapdoor clause. By W3 the wraps can then be made independent of their keys, and so the streams uniform, unless two values of $\mathsf{iv}$ agree. The term Brk covers different inputs of a derivation that hash to one value. No challenge of any proof is programmed.

For line tags, first make $\mathsf{com}$ and $k$ uniform and $a_i$ a random function of $(A_0,\nu,i)$, all drawn at the start. Then, in one step, resample $G$ on every line of an honest $\mathsf{com}$, except at its first point that passes (if none does, take $(0,a_i)$ as its base). The oracle and these points are now independent of $k$. The rest of the view reads $k$ only through $\Gamma_2(k)$. A query to a changed entry gives the slope $k$, a preimage that can be tested, for one of at most $n$ keys. So Theorem 1 of [Ambainis, Hamburg and Unruh](https://eprint.iacr.org/2018/904) gives the square root. Next make $\Gamma_2(k)$, the links, the $e_j$ and the streams uniform. Finally return to lines from the simulator's own seed, for $4(q+1)2^{-128}$. ∎

So a $V$ proof shows nothing of the history inside it, and a merge proof shows only its list, anchor, rank and size class. A bag still shows its members, with their ranks, anchors and lists, including claims that were cut. The chain shows only bodies and a seal, whose hiding is open (Section 1).

The keys must stay hidden for as long as anyone keeps a recording, since they mask $\mathsf{nk}$, the account and its signatures. A delegate who once proved a group's $V$ can decrypt its later versions. The theorem does not cover someone who reads the plan, or secrets that are revealed adaptively.

## 5. Moves

Assume the proofs are perfectly complete. Cuts of accepted stamps pass the four tests. A union or a lift of accepted stamps shifts all their members onto the newest anchor $\ell^*$, which must satisfy [age] for all the bundles. It draws only on a validator's state and the recent anchors. The outcome fails to pass with probability at most $`\mathsf{lw}_0+e_V`$. By [age], $`\mathsf{ep}(\ell^*)\le e+1`$ for every claim's epoch $e$, and an anchor lifts all anchors of its own epoch and the one before (§9). So the new paths exist, except where some member lists a $V$ claim of epoch $e$ at an anchor from an earlier epoch. Carried down, that claim yields a wallet proof at such an anchor, and [anc] and [xe] mark that proof as guilty unless a collision occurs. By E3, a merge succeeds on any accepted members compatible with its rank, arity and list size, if the merger draws its wrap again in the rare case that it misses $\mathsf{Wr}$.

Bounded-size stamps, on the other hand, are not closed under these moves. If we merge only full sets of $a$ members of one rank, in any order, until no full set is left, then a bag keeps at most $a-1$ members at each rank below the top. At Section 7's arities, the leftovers add up to 10.5 MB to a stamp. Cuts upset this count by leaving dead slots. Even in honest operation, sparse objects can climb to the top rank, and at that rank no further merge of them is ever possible. Rerandomizing a proof consumes a rank too, and so does hiding a cut. Should a bag outgrow the seal's slots, the block prover's only fallback is inputs that someone kept.

## 6. What the assumptions give

### Soundness alone is not enough

Take a sound proof system, and let its verifier also accept any preimage of a fixed value under a one-way function that is onto. Nobody can find one, so the system stays sound. But now every statement *has* an accepted proof, and a parent that proves "my child verifies" proves nothing. To let an attacker use this, we add a clause that only a real hash can trigger, after [Canetti, Goldreich and Halevi](https://eprint.iacr.org/1998/011).

Suppose $\Pi$ is complete and, under a random oracle $H$, extractable without rewinding. We choose for $f$ a linear map modulo an integer $q_f$, onto and one-way on binary vectors, for instance Ajtai's $z\mapsto Az\bmod q_f$ in suitable dimensions. A random output $y$ of $f$ goes into the verification key, and within this section $\lambda$ is a security parameter. On a circuit $C$ and an instance $x$, the contrived system $\tilde\Pi$ accepts either a proof of $\Pi$ or a preimage of $y$. A third option is an oracle-free program of size at most $l$ that runs within a fixed time bound and agrees with $H$ on $l+\lambda$ fixed inputs, accompanied by a proof of $\Pi$ for $(C',x)$. The circuit $C'$ evaluates $C$ under three-valued logic and rejects any output other than a definite 1. A witness for $C'$ mixes bits with disjoint blocks $z$ of unknowns, each the length of an input to $f$ and each assigned a value $y'_z$. At any point where $C$ applies $f$ to an entire block $z$, $C'$ treats the result as $y'_z$.

**Proposition S (soundness does not give recursion).** (i) Under a random oracle the program exists with probability at most $2^{1-\lambda}$, so $\tilde\Pi$ is extractable wherever $\Pi$ is, unless $f$ is inverted. It thus passes the usual analysis of a recursion, which idealizes the hash of one level at a time. (ii) With any real hash, $\tilde\Pi$ is sound for $C$ if $\Pi$ is sound for $C$ and $C'$, up to the advantage in inverting $f$. (iii) If that hash has a program within the bounds, a merge proof that reads its children only through the verifier of $\tilde\Pi$ can be made for any list of claims. (iv) A+$`d`$ with $\tilde\Pi$ for its wallet and merge proofs stays secure if the condition of (ii) holds for their circuits, under the other assumptions of Theorem U or Corollary O and with $y$ drawn as part of $\mathsf{crs}$.

*Proof.* Nobody finds a preimage of $y$. (i) Count the programs. (ii) Since $f$ is onto, a preimage of $y'_z$ can replace each block $z$, which turns a witness for $C'$ into one for $C$. (iii) Give each child the proof $z$, left unknown, with $y'_z=y$. Then $C'$ checks only the list. (iv) follows from (ii) and Theorem U. ∎

Our merge proof escapes (iii) because it also reads every bit of each child into the selective digest, so no child's proof can be left unknown.

### Size times loss

Must merged proofs be so large? To win a soundness game, a reduction has to hand over the false proof itself. Suppose that a proof has $p$ incompressible bits. An object of $\mathsf{sz}$ bits has room for about $\mathsf{sz}/p$ of the $N$ proofs that it merged, and the merger does not know which is false.

Our model uses oracles. A statement is $`x=\mathsf{Gen}_b(w)`$, for a pair of random injections with disjoint ranges and a witness $w$ of $\lambda$ bits. It is true if $b=1$, and $\mathsf{Dec}(\mathsf{td},x)=b$. Whenever $C(x,w)=1$, the prover $\mathsf{Prv}(C,x,w;\mathsf{ro})$ outputs $\mathsf{Tab}(C,x,\mathsf{ro})$, a random injection from $\lambda$ bits of $\mathsf{ro}$ to $p+\lambda$ bits, and $\mathsf{Ver}$ checks membership in its range. Circuits may contain gates for $\mathsf{Ver}$, $\mathsf{Gen}$ and $\mathsf{Dec}$.

For each of $N$ statements $x_i$, a wallet gives strangers a *release* containing at most $\alpha$ proofs, each on a different pair $(C,x)$. Move merges the releases into a single object of $\mathsf{sz}$ bits, excluding the statements. A proof generated by Move contributes only $\lambda$ bits to $\mathsf{sz}$ when no release proved its pair and the remaining bits identify that pair. The result concerns schemes in which, on a uniform reference string, three kinds of query are rare: a query on $\mathsf{td}$ by any party, a query on a witness $w_i$ by Move or the verifier, and a call of $\mathsf{Prv}$ by either on a pair that a release proved. The second is what hiding asks for. Without it, an object could simply list the $w_i$.

**Proposition B (size times loss).** There is an attacker that merges one false statement with $N-1$ true ones, such that the following holds. The attacker is not efficient, and reads $\mathsf{Tab}$ directly. Its object is accepted as often as an honest one, except when one of those rare queries occurs. Take a classical reduction that holds $\mathsf{td}$, runs the attacker $\mathsf{cc}$ times and sees only its inputs and outputs. Let $q$ count the reduction's queries and gates, and the queries that releases and Move make in those runs. Then the reduction breaks soundness with probability at most

```math
\mathsf{cc}\left(\frac{m}{N}+2^{\mathsf{sz}}\Big(\frac{e\,q\,\alpha N}{2^{p+\lambda}}\Big)^{m+1}+q\,\alpha N\,2^{2-\lambda}\right)+\frac{q}{2^p}\qquad\text{for every integer }m\ge 0.
```

*Proof sketch.* The attacker derives a position $j$, the witnesses and its randomness from the string by a secret function, and makes $x_j$ false. It runs the honest releases as if $`\mathsf{Gen}_0`$ and $`\mathsf{Gen}_1`$ were swapped at $w_j$, answering each call of $\mathsf{Prv}$ from $\mathsf{Tab}$ at a secret $\mathsf{ro}'$, and then runs Move. It aborts on the rare queries above. Only the attacker reads $\mathsf{Tab}$ at false points, so, lucky guesses apart, the reduction must name a proof of release $j$.

Fix all $x_i$ and $w_i$, and $\mathsf{Tab}$ away from the secret points. The $N$ choices of $j$ only relabel $\mathsf{Gen}$, and give the same $\mathsf{sz}$ bits. Run the reduction on each. If $m+1$ runs succeed, their $(m+1)q$ queries include $m+1$ of the $\alpha N$ proofs. A union bound over the $\mathsf{sz}$ bits and the sets of proofs gives the second term. ∎

If $m=\lfloor\mathsf{sz}/p\rfloor$ and $\lambda$ and $p$ are large, the first term dominates. Hence, in this model, the product of size and loss is at least roughly $Np$, the loss being the number of runs per break of soundness. A single rank attains this, to within the rate of its digest. When $N=1$, an object shorter than $p$ bits admits no efficient reduction. The bound does not address a reduction that uses the verifier's code or a specific $\Pi$. Also excluded are schemes that use $G$ in Move or Close, choose keys late, or decide truth under homomorphic encryption.

## 7. The price

The byte counts for the edited ledger are computed, by [a script](../../code/systems/one-proof-ledger/README.md), for blocks of 910 payments of one group apiece. The script starts from the witnesses of §10, the 168 kB history proof, two signatures of 29 kB, and 3,008-byte wraps. For A+5 it takes the sizes of merged objects from the cost model of [the page on lattice digests](../recursion/lattice-digest-link.md), where the digest has rate 1.16 and the merge proof 151 kB. That proof merges two groups at rank 1 and four objects at each rank after the first, yielding $W=512$. Section 5 of that page estimates the times.

| | Bounded-depth variant | A+0 | A+5 |
|-|-|-|-|
| Upload per group, kB | 158 | at least 401 | at least 401 |
| Merged object at ranks 1 to 5, kB | none | none | 455, 685, 957, 1,274, 1,669 |
| Block prover's input, MB | 144 | at least 365 | 7.0 at best |
| Uses of the random-oracle heuristic | 3 | 1, and 3 one-proof games | 1, and 9 one-proof games |

The encrypted witnesses enlarge the upload by 243 kB: 180 kB for $V$, the bulk of it the history proof, and 63 kB for $S$. A payment then exceeds the 170 kB that a unit of room has in the specification's mempool. The 401 kB figure counts the two proofs at 79 kB apiece, despite the growth of their circuits. The stream by itself costs 2,762 extra hash calls in $V$ and 935 in $S$, and on top of that each checks a wrap. Merged objects are sized starting from the same figure. Riders account for 3.7 of the 7.0 MB. Members left below the top rank add up to 10.5 MB, and cuts can add more (Section 5). If nobody merges, the input is that of A+0.

Less of this reaches the chain. Bodies are still 352 bytes, and the seal grows slowly as its work increases. The longer instances, once absorbed, double the number of Keccak calls the seal verifies. The unedited seal measures 152 kB for 910 groups and 171 kB for 4,096. We expect the edited seal for 910 groups to lie between the two, which puts a group at 540 on-chain bytes or less, up from 519 before the edits. Adding seven line tags raises this to around 830, after which a block with memos holds 817 payments.

**Quantum attackers.** We evaluate each term of Theorem U by the success of generic quantum search within the reduction's running time $T'$: $`T'^3/2^{256}`$ for a collision, $`T'^2\varepsilon`$ for a proof of round error $\varepsilon$, and $(T'/2^{75})^2$ for a forgery, by Theorem B′ on [the signer's page](../signing/recursive-hash-signer.md). The last figure is for up to $2^{30}$ keys with 256-bit seeds that sign at most $2^{64}$ messages each. It models the hash as a random function, which is a heuristic here, since the circuit of $S$ computes that hash. We take the edited proofs to be sized so that they retain the round errors of the unedited ones: [$`2^{-136}`$ for $V$ and $S$ and $`2^{-160}`$ for the history proof](../short-proofs/recursive-inner-proofs.md), and $2^{-132}$ for merge proofs. The table lists the $\log_2T'$ at which a term, multiplied by its count in the bound for Aut-b, climbs to $1/2$.

| Term | Count | A+0 | A+5 |
|-|-|-|-|
| Brk | $2+2W+2\sum W_r$ | 84.3 | 81.2 |
| EUF | $W$ | 74.5 | 70.0 |
| DEL | $W$ | 79.5 | 75.0 |
| CS | $2W$ for wallet proofs, $2\sum W_r$ for merge proofs | 67.0 | 60.1 |

At $\varepsilon=2^{-132}$, the term $\kappa$ hits $1/2$ at $Q=2^{64}$. The classical components of $T'$ are smaller than these figures. The biggest is decoding $2^{24}$ seals, around $2^{57}$ field products according to the estimates in Section 4 of [the seal's page](../recursion/masked-wallet-aggregation.md). Thus, if quantum random-access memory is available, $T'$ is close to $Q$, leaving some 64 bits for A+0 and 60 for A+5. Corollary O involves neither $\kappa$ nor recording, and with five ranks retains the 60. In the absence of such memory, recording needs $Q^2$ gates, which cuts this to 33 and 30 bits. The expressions for collisions and for proofs carry no constant factor, whereas $\kappa$ carries 8. The same 8 would take 1.5 bits off the rows for DEL and CS. With such memory, and after the classical work, that would leave 57 to 58 bits for A+5 in place of 60, and still 64 for A+0.

Yet $Q$ also counts the queries of honest block provers. Under our compilation the unedited seal takes $2^{24.8}$ queries, two for each column of its oracles and the rest for grinding. That makes $2^{49}$ over $2^{24}$ blocks, and recording them at a cost of $Q^2$ renders the bounds vacuous. Since these queries are classical, a reduction can hold them in a classical table, as Theorem 1 on [the page on gap covers](lock-first-ledger.md) does. $T'$ is then close to $Q_qQ$, where $Q_q$ is the number of quantum queries, and the bits fall to 18 and 11. All these figures presume a practical seal. The IOP of Section 1 takes $2^{44}$ queries per seal at $2^{38}$ blocks, so that $2^{20}$ honest seals alone bring the quantum $\kappa$ to about $1/2$. The LWE terms come in addition, and so does SIS within the merge proofs' CS. The digest's LWE instance targets 128 classical bits before the loss. The merge proof itself is analyzed for classical attackers only.

## 8. Open points

The proofs leave three questions unanswered: a practical seal for the edited relation, a seal that hides under our compilation, and a compact merge proof that is culpably sound and WI at once. Supply and authority are dealt with by Theorem U. For the edited ledger, the specification's Theorems 4 (state and liveness) and 6 (the device) are still open. Upgrades, the transparent pool and checkpoints are open as well; checkpoints because the reduction inspects every rider since genesis. A wallet proof of any new type would require a dedicated encrypted witness.

## 9. Related work

Encrypting the witness under a key in the reference string is a classic route from soundness to extraction. Kosba et al. develop it in [C∅C∅](https://eprint.iacr.org/2015/1093) (Theorem 2), and prove the private ledger [Hawk](https://eprint.iacr.org/2015/675) secure from extractable proofs (Theorem 1). [Groth](https://eprint.iacr.org/2009/390) builds short arguments that are culpably sound. [Note 000001](../../../000001-threshold-ml-dsa/ideas/aggregate/extractable-digest.md) plants a key within its security proof, in the parameters of a short lattice digest that opens one signature of an aggregate.

Closest to our ranks are the multi-hop batch arguments of [Devadas, Goyal, Kalai and Vaikuntanathan](https://eprint.iacr.org/2022/1236), from LWE. [Nassar](https://eprint.iacr.org/2026/1785) (Section 1.2) describes the folklore step that we repeat, a somewhere-extractable hash with a succinct argument. [Paneth and Pass](https://eprint.iacr.org/2026/662) merge proofs of deterministic computations to any polynomial depth. [Brakerski, Farber Brodsky, Paneth and Solomon](https://eprint.iacr.org/2026/678) do so for languages that a trapdoor decides, by a method that Proposition B does not cover. The barriers of [Gentry and Wichs](https://eprint.iacr.org/2010/610) and [Chen and Jin](https://eprint.iacr.org/2026/1144) concern succinct proofs whose truth the reduction cannot decide, whereas our objects hold a whole witness that a key decrypts.

For lower bounds akin to Proposition B, see [Campanelli, Ganesh, Khoshakhlagh and Siim](https://eprint.iacr.org/2022/638), [Cheng and Goyal](https://eprint.iacr.org/2024/1603), [Brakerski, Holmgren and Kalai](https://eprint.iacr.org/2016/459), and [Hubáček and Wichs](https://eprint.iacr.org/2014/669).

Line tags are closest to the work of [Ganesh et al.](https://eprint.iacr.org/2022/1618), who apply Fischlin's technique to the values of a polynomial, and whose framework [Badertscher et al.](https://eprint.iacr.org/2024/1549) make transparent. [Kondi and shelat](https://eprint.iacr.org/2022/393) and [Ciampi, Della Monica and Visconti](https://eprint.iacr.org/2026/145) also build on that technique. [Ambainis, Rosmanis and Unruh](https://eprint.iacr.org/2014/296) show that, relative to an oracle, it can fail against quantum provers. [Unruh](https://eprint.iacr.org/2014/587) gives a transform of sigma protocols that is secure against them in the random-oracle model.
