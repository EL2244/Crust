# Two extensions of the recursive ledger: co-payers, and memo privacy for a fixed hash

This page continues [the recursive ledger](recursive-pruned-ledger.md), our model of [the recursive design](recursive-design.md), which checks sums and signatures inside hash-based proofs that anyone can merge. That ledger allows one payer for each transaction, and proves its privacy with a random oracle. Here we relax these two conditions, one at a time.

Several people can fund one payment, each approving only a part of it, if each output commits to a list of who pays how much. Then any output that none of them has seen must be paid for by someone else (Proposition 2, in Part 1).

Encrypted memos stay private when the hash is a fixed function. This holds in the game of the ledger's Theorem 13, where the members of a shared account are distinct honest devices and no prover is hired. It holds with ideal proofs, under assumptions on the hash and the KEM, provided that a note is opened to the attacker right after it is planned or never (Theorem 14, in Part 6). As with the random oracle, payees' keys must give unpredictable ciphertexts, as those from key generation do, or else the memo needs a small change. The proof treats a wallet's secrets as PRF keys, and finds an order in which their PRFs can be replaced by random functions. The random-oracle results are for classical attackers, but this one also covers a quantum attacker whose messages are classical.

Parts 2 to 5 are for reference. They list which secrets each party learns, what some derived secrets leave out, and what Lean checks.

We keep the recursive ledger's notation, and a symbol that is not defined here is defined there. It has Lemmas 8 to 11, Theorems 8 to 13 and Corollary 5. Lemma 3, Theorem 3 and Corollary 2 belong to [the base ledger](hash-signature-ledger.md) that it extends, and Theorem 7 to [the base ledger's supplement](hash-signature-ledger-games.md). A *word* has 256 bits. A *break* is a hash collision, a preimage of zero or the proofs' [simulation trapdoor](../../08-zero-knowledge.md). The last is a preimage of a public constant, and whoever found one could forge proofs. The constant is derived from the chain's identifier, so nobody generates a secret. Rules are cited by the ledgers' numbers, V for the statement about values, N for validators and D for devices. The four *modes* of counting an account's signers are Qu (a quorum in one group), Sp (spread over groups), Cy (a tally carried from step to step) and Eo (signing and proving in either order).

## 1. Shares

The inputs and outputs of a transaction are proved in *groups* of four, and each group publishes a hash of its contents, its *descriptor*. A payer's *device*, which holds the seed, recomputes the descriptors in a *range* $[\mathrm{lo},\mathrm{hi})$ of groups, displays their contents and signs on the user's approval. This is a *run*. In the recursive ledger, rule D2′ makes the range the whole transaction. The base ledger's D2 allows partial ranges, but each pays only for its own outputs.

If payers are to share an output, it is not enough to show it to each of them. Suppose that Eve assembles a transaction with an output of 10, and asks both Alice and Bob to pay for it in full. Each sees the true output and approves. Now 20 has come in, and Eve takes the spare 10 through an output that neither has seen.

So we write the division into the output itself. Each output already has a random blind $\theta$ under its descriptor. We make $\theta$ the hash of a list of *shares*, such as "Alice's range pays 6 and Bob's pays 4". Each device pays its own share, after checking that the shares add up to at most the value. To show the two devices different lists, Eve would need a collision. The circuits do not change, since to them $\theta$ is just a word.

### The rules

One bit in a row of the ledger's upgrade table admits co-payers. It is off in the recursive ledger and in the recursive design. When it is on, ranges may be partial. The rules below then replace D2′, and the device checks less of the memo.

The rules also divide $\mathrm{vb}$, the value that leaves for the *transparent pool* of public coins, which is negative for a deposit. Its list sits in the blind $`\mathrm{rcm}_{*}`$ of the *fee note*, a change note of value $w$ in the last group, from which the fee is taken. A range *holds* the notes made in its groups.

A share is a triple $(\mathrm{lo},x,x')$ of natural numbers. It assigns $x$ of the note, and $x'$ of $|\mathrm{vb}|$, to the range that starts at $\mathrm{lo}$. Sums are over one list, in integers.

1. An output's $\theta$, or $`\mathrm{rcm}_{*}`$, may be the hash of a random word and a list of shares, under a tag of its own. A request to a device may open such blinds. An unopened blind counts as an empty list.
2. Unless the range is the whole transaction, the request must open the blinds of all the notes that it holds.
3. The request may list *outer* notes, which are outputs or the fee note outside the range. It lists each at most once, with an opening of its descriptor down to that note.
4. The list of an output of value $v$ must have $\sum x\le v$. That of the fee note must have $\sum x=0$ and $\sum x'\le|\mathrm{vb}|$.
5. The range *funds* $v-\sum x$ of each output that it holds, and the $x$ assigned to it of each outer output.
6. If it holds the fee note, it also funds $w$, and all of $|\mathrm{vb}|$ but $\sum x'$. Otherwise it funds the $x'$ that the fee note assigns to it. Either way, its part of $|\mathrm{vb}|$ is counted with the sign of $\mathrm{vb}$.
7. The range's inputs must equal the total that it funds. Keys of transparent inputs sign only if it funds all of $\mathrm{vb}$.

The memo has an encrypted *entry* for each payee, and one *change field* that gives the fee note. The ledger's check D5 recomputes these from the device's own account keys, so two accounts could not both pass it. A partial range therefore checks the change field only if it holds the fee note, and entries only for the outputs that it holds or lists as outer. For an outer output, it takes the KEM's randomness from the request, and skips the two fields that are masked under the holder's key. An account finds its payments to itself through those fields, so it refuses such a payment as an outer output. The results of this part do not rely on the memo check.

### What the rules give

A spend still needs its account's approval, and displays are still true. Precisely, Theorem 9(a) and Theorem 3(b) to (d) and (f) keep their proofs, apart from the clause on D2, and so does Theorem 9(c) for the inputs in a run's range. Two of the ledger's modes of counting signers still force whole ranges (Lemma 11(b)). One is Eo. The other is Sp for a *wide* account, whose signers do not fit in one group.

Theorem 3(e), which bounds where approved value can go, must be replaced. A *version* of a transaction is one proved instance of it.

**Proposition 2 (shares, in place of Theorem 3(e)).** Let $Y$ be a version as in Theorem 9, and take runs on its digest $\mathrm{tx}$ that pass these rules, on distinct ranges. Up to a break, they together fund at most $v$ of each output of value $v$, and their parts of $\mathrm{vb}$ sum to between 0 and $\mathrm{vb}$.

Now take the outputs that no run holds or lists as outer, together with $w$ if no run holds the fee note. They are worth at most the inputs outside all the ranges, plus any part of a deposit that no run takes. That part is 0 if one of the runs signs for the transparent input $\mathrm{id}$.

*Proof.* A descriptor fixes each $\theta$ or $`\mathrm{rcm}_{*}`$ under it, and that blind fixes the list. Distinct ranges are disjoint by Theorem 3(d), so they differ in $\mathrm{lo}$. Hence the runs that list a note as outer take disjoint shares of one list, or none if they leave it unopened, and a run that holds the note funds only what the list leaves over. This gives the first claim. For the second, each run's inputs equal what it funds. Subtract these equations from the balance of the whole transaction, which is Lemma 3(a). ∎

Nothing here stops Eve from having Alice pay twice for one debt, with different inputs, even in two ranges of one transaction. Nor is the proposition a full bound on theft by a co-payer, who can also act through the memo, which a partial range checks only in part. So the recursive design keeps to one payer (Appendix I of [its specification](recursive-design-specification.md)), and [the page on co-funded bundles](../wallets/co-funded-bundles.md) explores other rules.

The ledger's other results on wallets, among them delivery, spendability and privacy, are proved only for whole ranges. We also do not model the transparent pool's side of an outflow that a range pays only in part, or whether the members of one account see the same display.

## 2. What each move reveals

For public memos and ideal proofs, Theorem 12(a) simulates the attacker's view from a symbolic leak. To read that leak, we need to know which secrets each of the attacker's moves gives away.

Each honest secret or hash is a *node*. A hash is *open* if all the nodes among its arguments are known, and a node is *known* if it is open or a move has *shown* it. A shown node that is not open looks random, except that it may repeat. An open node comes with a *recipe* for computing it, which reveals any numbers among its arguments.

For example, a prover hired to check a spend's signatures is shown $`H_{\mathrm{hv}}(\mathrm{vr})`$, but not the secret $\mathrm{vr}$ from which the account's viewing keys derive. So it can recognize the account when it returns, but does not get those keys. The moves that matter here are these.

- *Release* shows a finished version.
- *Job* and *JobS* show what a hired prover needs for one group's statement about values or about signatures. Under Eo, a *link* replaces JobS. A job holds no *cache*, a wallet's saved proof that its notes were not spent in some past period; a separate move shows one.
- A *request* shows what passes between a device and its *host*, the computer that lays out a payment as a *plan*.
- A *view* shows $\mathrm{vr}$ and the account key $\mathrm{avk}$, and *Corrupt* shows a seed.

Requests, views, JobS, links and Corrupt are the *key moves*. An account's *roster* lists its members' keys, one pair to a *seat*, and each member of a shared account contributes a *part* to $\mathrm{vr}$. A malicious or corrupted member counts as a view that also shows the parts, even if the roster is refused. Transparent keys and their digest $\mathrm{lz}$ are read as plain words.

The table extends Appendix B of the base ledger. Jobs are on the node's own group $j$ unless it says otherwise, and the last column names only the arguments that decide.

| Node | Shown by | Opens when these are known |
|-|-|-|
| seed | Corrupt | never, as it is not a hash |
| $s_1,s_2,\mathrm{sk},\mathrm{ask}$, the MAC's key | nothing | seed |
| signing key $r$, token key $\mathrm{tk}$ | key moves on any roster that holds them | seed |
| a roster's leaf | key moves | $\mathrm{tk}$ |
| a roster's root $\mathrm{kr}$ | key moves | all its leaves |
| $\mathrm{avk}$ | key moves | $`H_{\mathrm{hv}}(\mathrm{vr})`$ |
| $`H_{\mathrm{hv}}(\mathrm{vr})`$ | key moves | $\mathrm{vr}$ |
| part | Corrupt, a malicious member | seed |
| $\mathrm{vr}$ | view, Corrupt, a shared account's request | $\mathrm{sk}$, or all parts |
| a device's MAC on a roster | request | seed |
| a host's one-time key | request | its $r$, $\mathrm{tk}$ and $`H_{\mathrm{hv}}`$ |
| that key's $`r,\mathrm{tk},H_{\mathrm{hv}}`$ | JobS, link | never |
| $\vartheta$ | JobS on $j$ or $j+1$ | never |
| $\zeta$ | request, link | $\vartheta$ if wide, with the bound $\mathrm{bd}$ in the recipe; otherwise never |
| $\gamma$ | Job, JobS | $\zeta$ |
| $\eta'$ | request | never |
| $\eta$ | link | $\eta'$ |
| published blinded key $\mathrm{ot}$ | Release, link | $\eta,\mathrm{tk}$; never for a host's key that is separate from its one-time key |
| other blinded keys of tokens | request, link | $\eta,\mathrm{tk}$ |
| items, $`\mathrm{cc},H_{\mathrm{dl}},H_{\mathrm{dr}}`$, joins, roots | Release, jobs, request | at once, but $`\mathsf{s}_0`$ in a link needs all descriptors |
| tally of signers $\mathrm{ok}$ | JobS | at once, with $\mathrm{set}$ in the recipe |
| nullifier key $\mathrm{mk}$ | cache | $\mathrm{ak},\mathrm{nk},\mathrm{rcm},\psi$ |
| facts, trails, caches | cache | at once, with the intervals in the recipe |
| input name | request | $\mathrm{cm}$ |

**Proposition 3 (reading the leak).** Take the model of Section I.1 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md), without the move Steal, which shows a corrupted account's plan.

- (a) The nodes that the recursive ledger adds are shown and opened only as the table lists.
- (b) The base ledger's table changes as follows. A request shows the notes, $\mathrm{tx}$ and all $\theta,\beta_p,\rho,\sigma$, so the descriptors $A_j$ and the commitments $\mathrm{cm}$ open. Any JobS shows $`A_{j-1}`$, so $\mathrm{tx}$ opens if there are $c\le 2$ groups. A wide one also shows $\beta'$, and all $\mathrm{ak}$ and $\mathrm{rest}$ of group $j-1$, so $`A_{j-1}`$ opens. A link shows $\beta_p$ and $\mathrm{rest}$.
- (c) An output's nonce, its *pad*, still opens only by a job. A nullifier opens only by a cache, or with $\mathrm{ak},\mathrm{nk},\mathrm{rcm},\psi$ together.
- (d) The keys $r$ and $\mathrm{tk}$ repeat with the seed and the account's type and label, rather than with the account. A part repeats with the seed, label, $\mathrm{lz}$, threshold $\mathrm{thr}$ and leaves. So moves on other rosters can open leaves and $\mathrm{kr}$ and, if malicious seats copy honest keys, $\mathrm{vr}$.

*Proof.* A plan's random choices, its *seeded words*, never open, since its word $z$ or the host's key $\mathrm{hk}$ stays secret. The second column follows from the definitions of the moves, and the third from the rows of each node's arguments. No added move shows a pad's blind $s$, and only caches show $\mathrm{mk}$. Repeats are read off the arguments of each hash. ∎

Section I.2 of those proofs lists all the repeats. The last clause of (d) is an attack on our shared accounts when a label is reused. The attacker invites each member in turn to a new roster with the same label, threshold and transparent keys, and fills the other seats with copies of the other members' public keys. Each member computes the same part as for the true account, and the parts together give its $\mathrm{vr}$.

[Random plays of our executable model](../../code/systems/recursive-pruned-ledger/node_table.py) agree with the table. They do not test trails, repeats across rosters, or when descriptors, pads and nullifiers are shown.

## 3. What derived words leave out

A hash that leaves something out takes the same value whatever that thing is. [A script](../../code/systems/recursive-pruned-ledger/bindings.py) traces which parameters the main derived words depend on. The following omissions have an effect.

- The keys $\mathrm{sk},r,\mathrm{ask}$ read the account's type and label, but not the rest of its roster. So two rosters with one label get equal keys, and it is the device's check D1 that stops an approval for one from serving the other. Nor do the keys read the upgrade in force, so a stolen key stays good in every row whose mode uses it.
- The MAC reads neither the upgrade nor the time, so a stale roster stays valid.
- A plan's seeded words do not read the signers, apart from a wide account's bounds. If moves name signers by member, a replayed $z$ shows whether two bounds agree (Theorem 12(a)).
- The index and $\mathrm{rcm}$ of a *mint*, a note made in the clear, read neither its $\mathrm{id}$ nor its value. So mints to one address share $\mathrm{ak},\mathrm{nk},\mathrm{rcm}$.
- An input's name on the display hashes $\mathrm{cm}$ with no secret, so whoever learns the name finds the note on the chain.
- The memo mask $\Pi_5$ reads no descriptor, so a crafted KEM key whose ciphertexts repeat could link a payer's payments. This is why Part 6 has its conditions (i) and (ii).

## 4. Counterparts in the recursive design's Lean

The recursive design has [its own Lean model](../../lean/shared/recursive-ledger/). The table gives the nearest counterparts of our results there. No formal map connects the two models. Theorems "from bytes" start from accepted blocks, under hypotheses on their proofs that follow the table.

| Our result | Lean names | How they differ |
|-|-|-|
| Lemmas 8, 9 and 11(c) (merging) | `lift_sound`, `RecursiveSoundness.sound`, `okt_signed`; from bytes, `rec_chainP` | The steps are narrower, with $\lambda=16$ slots. |
| Lemma 10 (caches) | `CachedHistory.Der`, `CachedHistory.val_R`; from bytes, `rec_mix`, `rec_all` | The steps are the same, but the serve step is a hypothesis except in `rec_all`. |
| Theorem 8(b) (supply integrity) | `Fam.Ok.ledger`; from bytes, `span_mixS`, `span_head`, `span_mixX` | The first also needs witnesses of the signature statements. The others cover, in turn, the bounded-depth variant, compact archives, and tables that mix the modes Sp and Cy. The first assumes that no identifier repeats, and so do the second and third, unless the node also checks the transparent pool. |
| Lemma 11 (quorums) | `quorum_sound`, `spread_sound`, `account_S`; for Eo, `hu_end` | Part (a) for the modes Qu and Sp. The first says which keys the circuit passes to the signature check, with which message. For Eo there is only a step on the device's side, from equal items to equal statements. |
| Theorems 9 and 10, Corollary 5(a) (spend authority, delivery) | `dev_words`, `one_end`, `DefaultFormat.whole_paid`; from bytes, `span_device`, `span_deviceH` | They add the device's displays, and omit Corollary 2. `dev_words` assumes that no identifier repeats, and so does `span_device`, unless the node also checks the transparent pool. `span_deviceH` concludes for witnesses under a large enough age cap. |
| Corollary 5(c), (d) | `again_once`, `enrolled` | They are for named notes. |
| Theorem 11 (spendability) | `wide_release`, `span_live`, `seed_back`, `group_back`, `wide_back`, `grid_phi` | They are weaker, omit caches and Eo, and are not composed with the validators' rule N5′. |
| Proposition 2 above | `out_once`, `tail_once`, `no_sink` | Not from bytes. The parts of $\mathrm{vb}$ are bounded only from above, and the clause on a run that signs for $\mathrm{id}$ is missing. |
| Theorems 12 and 13 (privacy) | `honest`, `served`, `four` and `active` in the namespace `SettingsPrivacy`; `four_cell`, `memo_fresh`; on distributions, `quiet_K` | They use symbolic terms, and cover classes of honest plays. Malicious moves are covered only in classes so narrow that one further move can fall outside them. They omit void outputs, Eo and decryption. |

For recursive proofs, `span_deviceH` and `span_mixX` take as given a valid derivation, the list of steps behind each proof. The three `rec_` theorems start from the circuits instead, and assume that a mechanical check of them passes, which for our circuit files [trusts a compiled run](recursive-machine-checks.md). Of these, `rec_mix` and `rec_all` are given witnesses, and `rec_chainP` assumes extraction. All three also assume that the history proofs inside decode to witnesses, and `rec_all` and `rec_chainP` assume the same of the sync service's proofs. Proofs of bounded depth are treated only layer by layer, also under a mechanical check. The theorems `rec_chainP`, `rec_all`, `rec_mix`, `span_mixX` and `span_deviceH` cover only chains with constant issuance, no undoing of blocks and no two rows on one verifier key. The check behind `rec_all` and `rec_chainP` applies to one test network only.

## 5. Lean for the recursive ledger

[The ledger's own Lean development](../../lean/systems/recursive-pruned-ledger/) proves Proposition 2, as `share_bound`, for any hash, given N1 and witnesses of V2, V3, V5 and V6, the rules that open the descriptors, bound the amounts and compute the pairs. The example that meets its hypotheses is a toy. The other results of this page are not in Lean.

The folder's README lists the ledger's results with their Lean names and scope. For Theorem 13, the formal work stops at the game hops and a special case (`enc_memo_closed`; see Part 6). In that case every entry is closed, there is no scanning, no move Tell and no viewed account, and the memo's keys are drawn independently. The game hops and the special case both carry a bound other than that of Theorem 13, and both put the memo outside $\mathrm{tx}$.

## 6. A fixed hash

Theorem 13 proves memo privacy with a random oracle. But nearly every hash that hides something has a secret argument, so we can try to treat it as a PRF under that argument. The difficulty is that a PRF assumption applies only to a key that is uniform and used for nothing else, while a memo exists to carry keys.

A payee's *entry* in the memo is a KEM ciphertext $\mathrm{ct}$ and some masked fields. The shared secret $\mathrm{ss}$ is hashed to a key $\mu$, whose masks $\Pi_1,\Pi_2,\Pi_3$ hide the address $(k,\mathrm{pk})$ and a word $\xi$. In turn $\xi$ gives the mask $\Pi_4$ on the value and text and, through a hash $\mathrm{sd}$, the note's blind $\mathrm{rcm}$. The payer's outgoing key $\mathrm{ovk}$ supplies the KEM's randomness. It also gives $\Pi_5$ and $\Pi_6$, which mask the payer's copies of $\mu$ and of a hash $\mathrm{hr}$ of the address. Finally, a key $\mathrm{xk}$ gives the mask $\Pi_7$ on the memo's *change field*.

So $\xi$ cannot serve as a PRF key until the mask on it is uniform. That mask is keyed by $\mu$, which must wait until $\mathrm{ss}$ and $\Pi_5$ are uniform, and both of those depend on $\mathrm{ovk}$. We therefore work down from the seed, and use the KEM's security halfway.

Scanning raises a second difficulty. A wallet makes *trials* on every memo: *In* tries an entry under the KEM keys from its incoming key $\mathrm{ik}$, *Out* tries it under $\mathrm{ovk}$, and other trials read the change field and mints. A trial unmasks a field and then uses the result as a key. An attacker who posts two fields under one mask thus makes the wallet use two keys with a known difference, about which a PRF assumption says nothing. We avoid such related keys by bounding each trial alone, in a game that computes no other.

### The theorem

In the game of Theorem 13, the attacker sends pairs of moves and guesses which side is run. The two sides must agree in public data and in the wallets' *verdicts*, such as whether they credit a note. Proofs are ideal, and the attacker builds the chains. Some accounts are *viewed*, and show their $\mathrm{ik}$ at the start; other KEM keys are *hidden*. The move *Open* shows a note with its $\mathrm{rcm}$, and *Tell* also shows its $\xi$. An address is *seen* once it is shown with its KEM key, or a note to it is told.

An honest entry is *closed* unless it pays a viewed account's issued address, or an address that the attacker made up. For those other payees, Theorem 13 assumes either (i) that their keys are possible outputs of the KEM's key generation, or (ii) a variant of the memo in which $\Pi_5$ also reads the last descriptor, and entries whose ciphertexts have one hash keep the payees' order.

A fixed hash cannot be programmed, so a commitment that the proof has replaced by a random word cannot be opened later. We therefore ask for *early openings*. Each $\mathrm{rcm}$ is first shown right after its plan, before any move but Open and Tell, or never. Each note is told at its first opening, or never.

The bound has these terms, with the running times of Theorem 13.

- For a uniform key of any of the 27 kinds in the table below, the hashes that it keys form one PRF, with advantage $\epsilon$. A preimage of a uniform word, under any tag, is found with probability at most $\epsilon'$, and a break with probability at most $\epsilon_c$.
- $Z$ bounds the nodes, counted over both sides. It also bounds the sum, over the kinds, of the most keys of that kind in any hybrid, for which 27 times the nodes will do. $Q\ge Z$ bounds the words in the game, but omits the attacker's own hashing. We take $\epsilon,\epsilon',Q,Z$ as in Theorem 7, counting also the hashes and words of all scans, run to the end, and of the rule's tests on both sides.
- $G$ bounds the honest KEM keys, $n_c$ the ciphertexts of plans and $I$ the address indices of one account. An index has 120 free bits, and the proof pays $ZI/2^{120}$ twice.
- The KEM's terms are those of Theorem 13: $\epsilon_i$ for IND-CCA, $\epsilon_J$ for the PRF that answers invalid ciphertexts and, following [Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708), $\delta_1$ for correctness, $\delta_2$ for weak robustness, $\delta_3$ for spread and $\epsilon_a$ for weak anonymity. Viewed KEM keys are still hashed from $\mathrm{ik}$, but the test of robustness does not need $\mathrm{ik}$, so this adds only $\epsilon$ to $\delta_2$. That test makes two keys and one ciphertext and never runs the attacker, so this $\epsilon$ alone is taken at the running time of that short program.

**Theorem 14 (memo privacy for a fixed hash).** Play the game of Theorem 13, as specified in Section II.1 of [the privacy and liveness proofs](../zero-knowledge/recursive-privacy-liveness.md), under (i) or (ii), with a fixed $H$, early openings, and the devices, perfectly correct signer and proof box that Corollary D1 there adds. The advantage is at most twice

```math
Z(3\epsilon+\epsilon'+5Q/2^{256})+2\epsilon_c+ZI/2^{119}+G\epsilon_J+Gn_c(\delta_1+G(\delta_2+\epsilon)+2Z\delta_3+\epsilon_i+\epsilon_a).
```

With public memos, in the game of Theorem 12(c) with fresh $z$ and early openings, the first two terms suffice. No move of these games shows a cache. So the key $\chi$ from which a note's nullifiers are computed may be a chaining value of the hash, as it is in the recursive design.

This carries Theorem 7 over to the recursive ledger. The full proof is that of Theorem D in the privacy and liveness proofs. The table gives the order of the keys, where $a\to b$ means that $a$ keys the hash $b$. Stages 1, 2, 4, 5 and 6 bring in 10, 1, 2, 10 and 4 kinds. [A script](../../code/systems/recursive-pruned-ledger/hop_graph.py) checks this order on the call graphs of random plays.

| Stage | Keys, in order | Their other uses |
|-|-|-|
| 1 | seed $\to s_1,s_2$; $s_1\to\mathrm{sk}$, parts, the MAC's key; $s_2\to\mathrm{ask}$; $`\mathrm{sk}\to H_{\mathrm{key}}`$; first part $\to\mathrm{vr}$ | none |
| 1 | $`\mathrm{vr}\to H_{\mathrm{key}},H_{\mathrm{hv}}`$, memo keys; $\mathrm{hk}\to$ seeded words; unviewed $\mathrm{ik}$, and every $\mathrm{ovk}$ and $\mathrm{xk}\to$ all their hashes | none |
| 2 | within one trial, $\mathrm{hr}\to\mathrm{sd}$ and the address's fingerprint $\mathrm{fp}$; keys of stages 4 and 6 | none |
| 3 | none, only the KEM | |
| 4 | closed $\mathrm{ss}\to\mu$; $\mu\to\Pi_1,\Pi_2,\Pi_3$ | $\mu$ is masked by $\Pi_5$ |
| 5 | $\eta'\to\eta$; $`\eta\to H_{\mathrm{ot}}`$; $`\vartheta\to H_{\mathrm{spr}}`$; kinds 4 to 10 of Theorem 7, which give $\mathrm{pk}$, nullifiers, descriptors and pads | none |
| 6 | $\xi\to\Pi_4,\mathrm{sd}$; any $\mathrm{sd}\to\mathrm{rcm}$ | $\xi$ is masked by $\Pi_3$ |
| 6 | $\mathrm{rcm}\to\kappa$; $\kappa\to\mathrm{cm}$ | as in Theorem 7; $`\mathrm{rcm}_{*}`$ is masked by $\Pi_7$ |

*Proof sketch.* Fix a side. We first let the wallets answer with the verdicts that the game's rules predict, and record releases without checking them. This is the real game until one of two flags is raised. Flag B is raised if:

- an honest request is falsely refused, or two pairs of keys have one leaf, which needs a break or a tie of drawn words (Theorem 11(a));
- a closed $\mathrm{ct}$ fails under its key, or is valid under another;
- a trial passes although it meets $\Pi_6$ or $\Pi_7$ at a point that no plan has used, or tries a plan's change field on a pair other than the return note's, or reads a mint, or reads another, invalid $\mathrm{ct}$ under a hidden key with the test of validity skipped.

Flag A collects the failures that can be tested on outputs of hashes and public words, with no key. It has the flag of Theorem 7, a break among the public calls and those of the attacker's proofs, and a secret $A_j$ or $\mathrm{cm}$ in a chain. It also has repeats among honest values that should differ, and a true $(k,\mathrm{pk})$ that is guessed or read from a misplaced closed $\mathrm{ct}$.

Until a flag is raised, the argument of Theorem 12(b) shows that an accepted version with an honest descriptor or an honest output's commitment is a copy of a release. The cases of Theorem 13 then show that every wrong verdict raises a flag.

*Stage 1* replaces each key's function by a random one, in order. At its turn, a key is uniform and used only by its own calls, since $\mathrm{vk}$, $\mathrm{tk}$ and $\mathrm{avk}$ are computed from outputs. A shared account's $\mathrm{vr}$ is keyed by its first part, and here we need the game's rule that all seats are enrolled, and so belong to distinct devices. If one device filled two, the key of $\mathrm{vr}$ could also be its input, and a contrived $H$ could mark the account.

*Stage 2* draws the ciphertexts in advance as in Theorem 13, on randomness that is now uniform, and adds their flag to A. It then pays for B and drops it, with the tests of validity. To do so, make the KEM's PRF random, take one trial and compute no other. The trial starts from a fresh uniform $\mathrm{hr}$, $\mathrm{rcm}$, $\mathrm{sd}$ or $\mathrm{ss}$, unless a change field unmasks to an index already in use. One PRF hop for each hash makes the tested $\mathrm{cm}$, $\kappa$ or $\mathrm{pk}$ uniform. Besides the terms in $\delta_1$ and $\delta_2$, this costs $\epsilon_c+G\epsilon_J+ZI/2^{120}+Z(\epsilon+2Q/2^{256})$.

*Stage 3* is Game 3 of Theorem 13. It makes each closed $\mathrm{ss}$ uniform, and redraws its ciphertext under a fresh key.

*Stages 4 to 6* continue down the table. With Out and the trials on others' change fields gone, each value of $\Pi_5,\Pi_6,\Pi_7$ that masks a key is read only once. The masked word is then uniform, and no longer counts as a use of that key. After stage 4 the same holds for $\Pi_3$, which A does not read. The hashes $\mathrm{at},\mathrm{hr},\mathrm{fp}$ of an unseen address reach only masks and replaced functions, and $\mathrm{mk}$ is looked up as in Theorem 7.

We skip a told $\xi$ with its $\mathrm{sd}$, and a shown $\mathrm{rcm}$ with its $\kappa$. By early openings, we know which to skip before the first call under them, as the memo, commitments and repeats can be computed after the openings. With stage 1, these hops cost $Z(2\epsilon+Q/2^{256})$.

Now the shown nodes that are not open, the masked words and the tested secrets are all uniform. Seen addresses and told notes are computed from words that the sides share, so nothing is programmed and both sides play one game. In that game, A needs a preimage, a break, a guess or tie of words ($2QZ/2^{256}$) or of indices, or a predicted ciphertext ($\delta_3$). These give the remaining terms. ∎

### How far it reaches

The reductions run the attacker once and never read its hash queries. So, as with Theorem 7, the theorem holds for a quantum attacker whose moves, chains and witnesses are classical, if the advantages of the hash and the KEM are taken against such attackers. This is [the one-run lift](../../12-quantum-proofs.md), applied in Section II.5 of the privacy and liveness proofs.

For values, take the ledger's counts: $2^{40}$ nodes, so that $Z=27\cdot 2^{40}$, with $I=2^{20}$ and $G=n_c=2^{40}$. We leave out the three $\delta$, and [price the advantages](../../code/systems/recursive-pruned-ledger/figures.out) by generic search on words alone, at a running time $t$ that includes the $2Gn_c=2^{81}$ calls of Gen and Enc. The indices add $2^{-53}$ to the bound. A quantum program has $\epsilon_c$ of order $t^3/2^{256}$, and $\epsilon_i,\epsilon_a$ of order $t^2/2^{256}$ if the KEM's randomness is one word, as in ML-KEM. These terms lead. The bound starts at about $2^{-10}$, at $t=2^{81}$, because it counts those classical calls as quantum steps, and it reaches 1/2 near $t=2^{84}$. Section II.5 of those proofs cuts the calls to $G+2n_c$, with $3Z\delta_3$ in place of $2Z\delta_3$. For a classical attacker $\epsilon_c$ is about $t^2/2^{257}$, and the bound reaches 1/2 near $t=2^{127}$.

The KEM's terms are assumptions on a fixed KEM. The proofs for ML-KEM that [the standard-parts design](standard-parts-design.md#the-bound-at-the-scale-of-a-chain) applies treat the KEM's own hashes as random oracles. That page multiplies their bounds by $2^{77}$, which is less than our $2Gn_c$, and the quantum one then reaches 1 by $2^{25}$ queries.

We used the ideal proofs to argue that an honest descriptor or output commitment, opened or not, appears only in a copy of a release. Theorem D also allows copies at another fee or epoch, and halts at any other use of these words. Part III of the privacy and liveness proofs and [the end-to-end argument](recursive-design-end-to-end.md) bound the halts for real proofs, those of [the recursive design](recursive-design.md)'s 81 kB variant, in the mode Cy with no upgrades or caches. Their further assumptions include extraction, hiding, correct circuits and unforgeable signatures.

The proof uses (i) only to bound, by the spread $\delta_3$, the chance that the ciphertext of an entry that is not closed stands in another entry before its release. So neither (i) nor (ii) is needed if $\delta_3$ is taken over every well-formed key, since Plan and D5 refuse the others. For ML-KEM-1024, [the specification](recursive-design-specification.md#memo-simulation) gives $\delta_3=2^{-255}$ under all keys at once, if the PRF that draws the noise is a random function independent of the matrix, outside an event of probability $2^{-366}$ over that function.

The theorem is about the wallets of our model. Host keys expanded from a seed, and the further levels through which the recursive design derives its seeded words, would be more kinds of key, and are not covered.
