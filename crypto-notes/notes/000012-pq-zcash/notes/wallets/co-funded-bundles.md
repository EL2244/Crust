# Co-funded bundles and shielded rewards without new circuits

Can two people pay for something together, in one shielded transaction? With curves this comes naturally. In Tachyon each *action* (a spend or an output) has its own signature, and value commitments add. So the format lets several accounts fund one *bundle*, the shielded part of a transaction.

[The recursive design](../systems/recursive-design.md) checks sums and signatures inside hash-based proofs instead. Its *device*, which holds the seed and signs when the user approves, protects its owner by reading the whole bundle and checking that it balances. So a bundle has one payer.

The circuits do not force this. The hashes that a bundle publishes already commit to a running sum of its values. A device that is shown the sums can work out what each other payer contributes, without seeing their inputs or change, and check that all of it goes to outputs on its screen. Section 1 turns this into six rules for the device. Given the proofs' witnesses, a bundle then costs an account at most what its screen showed, whatever its partners do (Theorem S). With its encrypted memo, a payment by two takes 4.4 kB on chain, against 2.3 kB for a payment by one. How a wallet should retry a joint payment that stalls remains open.

The design also refuses bundles with no input, so a miner cannot pay the block reward straight into a bundle. Section 2 admits that case with one consensus rule (Theorem U). Neither extension changes a circuit. We prove both theorems on paper, and their arithmetic in Lean.

## 1. Several accounts in one bundle

### What a bundle commits to

We use the recursive design's notation, in which each $H$ is a hash with its own tag and a *word* is 32 bytes. A bundle's $n$ actions fill $c$ *groups* of four slots, and group $j$ publishes one *descriptor*:

```math
D_j=H_{\mathsf{desc}}(\mathsf{rk}_j,\mathsf{rest}_j),\qquad \mathsf{rk}_j=H_{\mathsf{rk}}(\gamma_j,\mathsf{ak}_1,\ldots,\mathsf{ak}_4),\qquad \mathsf{rest}_j=H_{\mathsf{link}}(B_j,\rho_j,\sigma_j,p_j,e_{\mathrm{max}}).
```

- The keys $`\mathsf{ak}_i`$ are blinded hashes of one account key $\mathsf{avk}$, so a group belongs to one account.
- The word $\gamma_j$ hides them. The circuits leave it free. The device derives it from a random word $\zeta_j$ and the range $[\mathsf{lo},\mathsf{hi})$ of groups that it signs.
- $B_j$ commits to the kind and the note of each action. In the last group it also commits to the *fee note*, of value $w$. The fee comes out of this note, up to a signed cap, and the remainder is change.
- $\rho_j$ and the bit $p_j$ tie the new notes' nonces to an input (Section 2), and $`e_{\mathrm{max}}`$ is the last epoch for which the group can be proved. An epoch lasts 3.6 days.

That leaves the running sum $\sigma_j$. Let $`\mathsf{net}_j`$ be the group's spends less its outputs, and $v^{\mathsf{bal}}$ the value that the bundle sends to the transparent pool, Zcash's public coins. Then

```math
\sigma_j=\sigma_{j-1}+\mathsf{net}_j-[j=0]\,v^{\mathsf{bal}}-[j=c-1]\,w \pmod{2^{64}}.
```

Indices are modulo $c$, so the sums form a ring. It starts at a random value, and returns there only if the bundle balances.

Each group has two proofs. The action proof checks its notes and its step of the sum. The authorization proof checks that its account signed $(\mathsf{txid},\mathsf{lo},\mathsf{hi})$ for a range that contains the group. The txid covers all descriptors, the encrypted memo and any transparent part, whose first input is called $\mathsf{id}$ (0 if there is none). So the circuits already let different accounts sign different ranges. Only the device insists on $[0,c)$.

### The idea

Alice and Bob want to pay a shop 10, in one note, and split the cost. They take a group each:

| Group | Owner | Spends | Creates | Change in $\sigma$ |
|-|-|-|-|-|
| 0 | Alice | 9 | change of 4 | $+5$ |
| 1 | Bob | 8 | 10 for the shop, change of 2, a fee note of 1 | $-5$ |

In general each account signs one range of groups, its *tile*. The owner of the last tile is the *holder*, and the others are *guests*. The holder's tile contains the *common outputs*, whose positions form a list $K$ and whose total value is $v(K)$. What an account contributes to them is its *put*. So Alice's screen shows a put of 5, toward 10 for the shop.

A true screen is not yet enough. Three attacks on this first attempt explain most of the rules.

**Collecting twice.** A malicious holder invites two guests to put 10 each toward the same note of 10, and keeps the difference. So each device must add up all the guests' puts and compare the total with $v(K)$. It can, because a guest's put is the step in the running sum across its tile, and the descriptors fix the sums.

**A negative put.** The thief now adds a guest tile of its own, which spends nothing and creates a note of 10. Its put is $-10$, and the total looks right again. So the device reads each put as an unsigned number. Then $-10$ becomes $2^{64}-10$, which exceeds any $v(K)$, and one comparison stops both attacks.

**One account, two tiles.** The device keeps no state, and it is driven by an untrusted computer, the *host*. A malicious host can give Alice two tiles of one bundle, and present the second as a retry of the first. Both screens say 5, so Alice, unless alert to the different inputs, pays 10. We want the device to rule this out by itself. So a guest must *mark* its tile, by replacing one random $\zeta_j$ with a hash under the account's viewing secret $\mathsf{vr}$. A device that finds its own mark on another tile refuses to sign.

### The rules

On its own tile the device works as in Appendix A, §7 of [the design's specification](../systems/recursive-design-specification.md). It shows each output to a payee as a *line* (address fingerprint, value and text), and the account's own outputs as *kept*. It checks that the memo has a correct encrypted entry for each line, so that the payee will find the note. It also shows a short name for each input, by which a user can see that a retry shares an input with the first try.

Four of its checks go. The signed range need not be the whole bundle, the range need not balance alone, and actions outside it may go unshown. A guest may also show outputs as kept when $\mathsf{id}\ne 0$. (The holder, like a solo payer, then does so only if it is a single-key account whose transparent key is asked to sign.) Six rules take the place of the four checks.

1. **Open every group.** The device recomputes every $D_j$, those of other accounts from $`(\mathsf{ak}_1,\ldots,\mathsf{ak}_4,B,\rho,\sigma,p,e_{\mathrm{max}})`$. It uses $`\gamma_j=H_{\mathsf{seat}}(\zeta_j,\mathsf{lo}_j,\mathsf{hi}_j,K)`$, where the tag is new and $K$ is hashed with its length. The ranges must partition $[0,c)$ into two or more tiles, each group must name the tile that it lies in, and the signed range must be a tile.
2. **Add the puts.** For each guest tile, $`\mathsf{put}=\sigma_{\mathsf{hi}-1}-\sigma_{\mathsf{lo}-1}+[\mathsf{lo}=0]\,v^{\mathsf{bal}}`$, reduced into $[0,2^{64})$. These must satisfy $\sum\mathsf{put}\le v(K)$ over the integers, and the holder's put is the remainder. The signer's own put must equal its tile's spends less outputs, plus $v(K)-w-v^{\mathsf{bal}}$ if it is the holder.
3. **Test the marks.** A guest tile must have $`\zeta_{\mathsf{hi}-1}=H_{\mathsf{mark}}(\mathsf{vr},\mathsf{rest}_{\mathsf{hi}-1},D_{c-1})`$ if and only if it is the signed tile. A seed has eight single-key accounts, and the device also shows any mark that it finds from the others.
4. **Show the common outputs.** The positions in $K$ must be distinct and lie in the holder's tile. Each must open, through $B$, to an output for a public address (not a change address), and pass the memo check, for which guests use the holder's encryption randomness. Each is shown as a line, never as kept.
5. **Leave the rest to the holder.** Only the holder has the fee note, reads the transparent part, names $\mathsf{id}$ among its inputs and signs for it. No tile is signed with a one-time key, as the design otherwise allows for bundles without spends.
6. **Leave a record.** Each group with a guest's input must hold an output to the guest itself, perhaps of value 0. Its text, the *record*, is the address fingerprint of the first output in $K$ (or 0) and $(\mathsf{put},\mathsf{lo},\mathsf{hi})$, which the device computes itself. These fit the 64 bytes of a text. The memo's change field is the holder's, so a guest's device ignores it and requires a correct entry for each own output. Every other own output must have text 0, whether or not it is shown as kept, and in solo bundles too. A wallet looks for a record beside each of its spends, among its own outputs, which are those at inner (change) addresses. It looks even at outputs of value 0, which it otherwise ignores. If it finds one, it lists sent payments from that range only.

The record is for a guest that restores from its seed. The holder encrypted the common outputs, so without a record the guest would see value leave and not learn where it went.

The user compares the screen with the intended payment: the account, its role, the number of tiles, the marked accounts, the put, all lines, the deadline and the input names. A holder also compares the fee cap and the transparent part. A user who means to pay alone accepts only a bundle with one range.

### Building a bundle together

Each guest sends the holder its tile's size, its put and a fresh random word. The holder answers with an *offer*: its groups, their memo entries and the common notes. Its $`\zeta_{c-1}`$ hashes all the random words, which each guest's host checks. Each guest then builds its tile on its own $\rho$, pads it with empty outputs and sets $`e_{\mathrm{max}}`$ to the epoch in which it proves. It derives its randomness from the offer, the tiling, $K$ and the puts, as well as its usual secrets. One party completes the memo, all approve and prove, and anyone merges the proofs. A host answers only offers that its user has asked it to take up.

This takes three messages with two parties, and five with more. As a sketch of completeness, nothing here is circular, because $`D_{c-1}`$ reads no mark and $\mathsf{rest}$ reads no $\gamma$. Another account's $\zeta$ equals the signer's mark only by guessing a PRF value.

### What the rules guarantee

Both theorems on this page hold *given witnesses*: they take the witness of each accepted proof as handed over, which in the recursive design is an assumption ([Chapter 7](../../07-recursion.md)). They also hold *up to a break*, meaning that a counterexample exhibits a hash collision, a preimage of 0 or a forgery. That step only compares hash calls and signatures, so it is the same for classical and quantum attackers.

The first concerns the design's *scanning wallet*, which tries to decrypt every payment, and its *eight-key memo*, in which an account's addresses share eight KEM keys (§4 of [the recursive ledger](../systems/recursive-pruned-ledger.md)). An account's *policy* is a single key or, in a *shared* account, a threshold of several. A shared account is *set up soundly* if its policy has the keys and threshold that its members meant. The design's own setup does not ensure this, since it relies on a backup copy of the members' keys that passes through untrusted hosts. The section on shared accounts in [the page on paying once](paying-once.md) gives one that keeps no such copy.

**Theorem S (co-funding).** Let devices be those of the scanning wallet, with the eight-key memo and rules 1 to 6. Hosts and provers are arbitrary, and so are clones, replays and forks. Consider accounts that have lost fewer keys than their threshold and, if shared, were set up soundly. Take a bundle within the consensus size limits, its witnesses, and the approvals of its txid under these rules. Then, up to a break:

- (a) An account's note moves only if its policy signed a range that holds the note, and that range was shown truly.
- (b) All approvals read the same tiling, the same $K$ and the same puts. The puts are the true contributions, are nonnegative and sum to $v(K)$.
- (c) All approvals by one account have the same range and the same message. They also have the same screen for the shielded part, with two exceptions. When $\mathsf{id}\ne 0$, a single-key holder shows its own outputs and the fee note's change as kept only if its transparent key is asked to sign. And each member of a shared account sees the marks of its own seed's accounts. If two single-key accounts of one seed approve, one of the screens shows it.
- (d) An account loses at most its put and its own lines, those outside $K$. The holder may also lose the fee cap, the transparent payouts and the *surplus*, the transparent value left to the miner. No approved value reaches an unshown output.
- (e) Once the bundle is mined, payees find their lines as in the recursive design, up to KEM failures. For a common output these include failures on randomness that the holder picks freely, since a guest cannot test how it was derived. A restored guest that knows one of its inputs reads its put, the fingerprint of the first common payee and its own lines.

Supply integrity, that no value is created, is unaffected.

The proof is in Appendix A. Appendix B tries the rules on an executable model, and shows what goes wrong when checks are deleted.

### Costs

With an expiry, a body of $c$ full groups takes $64+288c$ bytes, and its eight-key memo takes $3+57c$ words (Appendix A of [the specification](../systems/recursive-design-specification.md)). Two payers, each with one input and change, and one payee need two groups. [We compute](../../code/wallets/co-funded-bundles/costs.py) these sizes on chain, without the proof:

| Payment | Body | Body and memo |
|-|-|-|
| One payer, in one group | 352 bytes | 2,272 bytes |
| Two payers, or one payer who needs a second group | 640 bytes | 4,384 bytes |
| Each further payer adds | 288 bytes | 2,112 bytes |

The memo has one ML-KEM-1024 entry per group, and the fee grows by the group too. So two payers cost what one payer would with a second group: about twice the bytes and twice the fee. For the same joint payment in Tachyon, where the signatures are outside the proof, [we count](../../code/shared/tachyon-sizes) a body of 1.1 kB. A guest's record takes a slot and an entry, so a guest fits three inputs in a group, and needs a further group for each line of its own.

Proving takes six [recursive steps](../systems/build-timings.md): two for each group and two to merge them. They sum to about 4.6 s in the design's 128 kB variant and 2.1 s in its 81 kB variant. To approve a solo payment, [an emulated device](../../code/systems/recursive-design-specification/firmware.out) at 64 MHz takes 5.6 s, or 8.8 s with slow flash, with a margin of 12% on the cycle counts. Two approvals in turn bring the totals to 16–22 s and 13–20 s. We estimate that our rules add under 1% to an approval of this payment, and 0.6% to a guest's for each further common output (Appendix C). A device's request grows by about 2.1 kB for each group of another account, so [the firmware's limit](../../code/shared/device-shell/README.md) of 64 kB leaves room for about 28 groups with one common output. One party hands the other a proof of 128 kB or 81 kB. Moving the payment to a new epoch takes new approvals as well as new proofs.

Two parts of rule 6 concern every bundle, joint or not. Wallets look for records, and devices test that other own outputs have text 0. Part (e) of the theorem needs both from genesis, even if the other rules come into force later.

### What others learn

We have only a sketch of privacy. Partners see each other's blinded keys $\mathsf{ak}$, which link uses of an address, and the holder's offer shows its keys before anyone has approved. Partners also see each group's net value, the common notes and the words that each action publishes. Inviting two addresses into one bundle tests whether they share a seed. Whoever makes an action proof learns that the bundle is joint. The public knows that a bundle with one group has one payer, and that common outputs lie in the last tile.

The mark itself should reveal nothing to those without $\mathsf{vr}$. It is a PRF value at a new point, because $\mathsf{rest}$ contains fresh blinding words. A subtler danger is that a partner copies a marked tile from an old bundle into a new one, and watches whose device refuses. That is why the mark reads $`D_{c-1}`$, which the holder knows to be fresh, and which the guests' random words make fresh for them. Two parties on the eight-key memo can omit the word and save a message. Whoever holds an account's viewing key can forge its mark, but that only blocks a payment.

### Where it stops

Theorem S is about one txid. A second bundle pays again, unless it shares an input with the first. The last party to approve can hold the bundle until it expires, about an hour by default, or abort. It will then recognize a retry by its nullifiers, the words that mark its inputs as spent. Two payers may each believe that the one common note settles their own debt. The holder has no record, and someone with its viewing key can plant false payments in its history.

**Open problem.** How does a wallet decide that a joint payment is paid or dead, without locking up its inputs or paying twice? [Our rules for paying once](paying-once.md) treat wallets that pay alone, which call a payment paid when they find one of its outputs on the chain. That test fails here, because the holder can mine the common note in another bundle, without the guests.

Here is a candidate, for a host that keeps its files and can tell which txid made each note. It needs that page's *signed floor*, a small change to the action circuit that binds each approval to the chain prefix that the host has read.

- A guest calls the payment paid if it finds its record, or any note under its txid. The record's nonce descends from the guest's own input, so it is mined only with the guest's approval.
- Failing that, the guest calls it dead if a common note appears under another txid, since no extension of that chain can make the note again. The screen must then say that the payee has a note whose memo entry is unchecked.
- Each party counts only its own inputs as shared or spent. The txid does not cover nullifiers, so a partner could announce a false one and then spend it. If the holder spends its input elsewhere, the guest waits for expiry.
- The holder counts only outputs in its own tile, since a guest can mine its change alone.

Whether these rules pay once is open.

The rules do not let parties share the fee or a transparent payout, or let two of them own transparent inputs. A shared account can take a tile only if its threshold fits the signature checks of one group, which number 16, or 2 in the design's bounded-depth variant. The rules exclude the design's options whose circuits open $\gamma$. They also exclude *chained change*, an approach to [paying once](paying-once.md) that keeps a log of payments under a change note.

Theorem S also covers only one of the design's wallets and signers, the scanning wallet with the hash-based signer. Of [three other wallets](../delivery/one-key-kem-wallets.md), the one with a single KEM key has no proof of delivery here, and needs the guest's random word even with two parties. Adapting the rules to the stateful channel wallet is open, and the light wallet's accounts must refuse joint bundles.

## 2. Input-free bundles

Every note has a nonce $\psi$, which must be unique so that two notes never share a nullifier. Validators prune old data, so they cannot check this against a list. The recursive design instead derives each $\psi$, through $\rho$, from an input of the bundle that makes the note. Equal nonces in two bundles then mean that one input was spent twice. The price is that every bundle needs an input, either a note or a transparent one.

A bundle without inputs has two uses. It can carry an aggregate proof, which we do not need, since proofs travel beside the bundles here. And it can shield a block reward. The design mints reward notes in the clear, each with its value visible.

For that second use, all we need of an input is a name that is used once. The block's height is such a name, as in Bitcoin's BIP 34.

**The draw rule.** The coinbase of block $h$ may name a txid that occurs exactly once in the block, in a new field. That bundle, the *draw*, takes $a=-v^{\mathsf{bal}}\ge 0$ from the reward. It must have expiry $h$ and fee 0. Its transparent part must have no outputs and one unsigned input, of value $a$, with

```math
\mathsf{id}=H_{\mathsf{draw}}(h,a),
```

where $`H_{\mathsf{draw}}`$ is the hash that makes all transparent ids, under a new tag. Every other transparent input must be an unspent output, as before. The amount $a$ counts as an output of the coinbase, in a sum over the integers. Any outputs to payees that the issuance rules fix come first.

The miner authorizes the bundle with a one-time key. Mempools refuse a draw, since its input is not an existing output. Wallets hold drawn notes for 100 blocks. Validators enforce that wait for the coinbase's transparent coins, but not for drawn or minted notes, since they cannot see which note is spent. If a miner spends such a note sooner, a reorganization that drops the draw also voids the payments that descend from it, whose payees cannot see where the value came from. If the ledger also adopts [the signed floor](paying-once.md), a draw's floor ends at its *anchor*, the chain state that its proofs refer to.

**Theorem U (draws).** Add the draw rule to the ledger. On any one chain, given witnesses and up to a break, the theorems on supply integrity, single spending, unique nonces, spend authority and pruning still hold (Theorems 1 to 4, 8 and 9 of Appendix A's two ledgers). Issuance does not rise, and only the author of the coinbase can draw. The privacy theorems for ideal proofs, public memos and a classical random oracle (Theorems 6 and 12) hold with draws as far as they hold without.

The theorems on delivery and liveness need a device's approval, so they say nothing about draws. The design never signs a public memo, and the theorems on encrypted memos, Theorem 13 of the recursive ledger and Theorem 14 of [its supplement](../systems/recursive-pruned-ledger-privacy.md), are not part of Theorem U. Nor is [privacy with real proofs](../zero-knowledge/recursive-privacy-liveness.md). Rule (G2) there lets a chain hold a planned transparent input only under a released txid, whereas any author of block $h$ may use the id of $(h,a)$ under a txid of its own.

A draw shows its total and its number of groups. And since its input names the height, the miner proves a new bundle for every height, won or not. That takes two recursive steps per group, and the scanning wallet needs a group per payee. These steps can be done ahead, for a fixed amount, and fees that arrive later are paid in the clear.

A draw of one group takes 2,336 bytes, besides its transparent part and the coinbase's new field. That is the 2,272 of a solo payment, and 32 each for $\mathsf{id}$ and the transparent part's digest. An otherwise empty block now needs [a block proof](../../conventions.md#our-sizes), of 107 kB or, in the 81 kB variant, 60 kB.

Bundles with neither an input nor a draw are still refused. They would move no value and pay no fee, but the design loses the privacy games that allow them (Theorem 8 of [the specification](../systems/recursive-design-specification.md)). Given witnesses, Lean proves supply integrity and single spending for [a variant](../../lean/wallets/paying-once/input-free-bundles) that accepts them (`Safe.ledger`).

## Appendix A. Proofs

We build on [the base ledger](../systems/hash-signature-ledger.md), which has Lemmas 1 to 7 and Theorems 1 to 6, and on [the recursive ledger](../systems/recursive-pruned-ledger.md), which continues the numbering with Theorems 8 to 13. As in §2 of the first, we take all hash calls named, now including $`H_{\mathsf{seat}}`$ and $`H_{\mathsf{mark}}`$, to have distinct nonzero values, since otherwise we have a break. A value then fixes its tag and arguments.

Bundles meet the size limits in consensus rule 2 of the recursive design, so $`n\,\mathsf{MAX}<2^{64}`$, where $\mathsf{MAX}$ is the largest value of a note. A *run* is an approval on which the device signed. $N_r$ is spends less outputs over the range $r$, as an integer.

### Theorem S

*Proof of (a).* The proofs of Theorem 3(a) to (c) and (f), and of Theorem 9(a) and (c), use one fact about the device: it recomputes each $D_j$ of the signed range, with $`\mathsf{ak}_i=H_{\mathsf{ak}}(\mathsf{avk},\beta_i)`$ for blinding words $\beta_i$. They read neither the shape of $\gamma$ nor the balance check, so they apply here, 9(c) to the inputs in that range. The authorization statement leaves $\gamma$ free. A tile is never the whole bundle, so the device's check labeled [78] in §7 of the specification's Appendix A admits only thresholds whose signatures fit within one group. By Theorem 3(b), only the last group has a fee note. ∎

*Proof of (b).* The txid fixes $v^{\mathsf{bal}}$, the memo and every $D_j$. Each $D_j$ fixes $`\mathsf{rest}_j`$ and $`\mathsf{rk}_j`$, and so $\gamma_j$. A run under our rules computes every $\gamma_j$ under the tag $\mathsf{seat}$, and a run under any other device rule computes some $\gamma_j$ under another tag, so the two never share a txid. Hence all runs read the same $`(\zeta_j,\mathsf{lo}_j,\mathsf{hi}_j,K,\sigma_j,B_j,\mathsf{rest}_j)`$, and by rule 1 each signs a tile.

By conditions 2 and 3 of the design's action statement, these $\sigma_j$ are the provers' too. A guest tile $r$ lacks the last group, so its sums telescope to $`\mathsf{put}_r\equiv N_r \pmod{2^{64}}`$. Each $B_j$ fixes which slots are used, and the kind and value of each action. So by rule 4, $K$ names distinct outputs outside $r$, at their true values. If $r$ has $n_r$ actions, then $n_r+|K|\le n$, and $`N_r<0`$ would give

```math
\mathsf{put}_r\ge 2^{64}-n_r\,\mathsf{MAX}>|K|\,\mathsf{MAX}\ge v(K),
```

which rule 2 refuses. So $`0\le N_r<2^{64}`$ and $`\mathsf{put}_r=N_r`$. The holder's put is nonnegative by rule 2. The ring balances (Lemma 3), so with the guests' puts true it equals the holder's spends less its outputs outside $K$, less $w+v^{\mathsf{bal}}$. ∎

*Proof of (c).* Suppose that two runs under one $\mathsf{avk}$ sign different tiles. At least one of these, $R$, is a guest's. The key $\mathsf{avk}$ fixes a hash of $\mathsf{vr}$, which devices recompute, so both runs use the same $\mathsf{vr}$. The run on $R$ found the mark there. The other evaluates the same call, finds the mark on a tile that it does not sign, and refuses. This uses no secrecy. So the account has one range and one message.

The notes, the fee note and the transparent part are fixed by (a) and the txid. A line is fixed by its note, because the note's commitment $\mathsf{cm}$ fixes its blinding word (Lemma 2(a)), and that hashes the fingerprint, value and text. The host may still choose which transparent keys and policy to ask for, as in a solo bundle, and the screen names them. For a guest, or when $\mathsf{id}=0$, whether an output is shown as kept depends only on the note, its position and the account. A holder with $\mathsf{id}\ne 0$ follows the specification's rule on kept notes, which is labeled [70] in §7 of its Appendix A. If shared, it shows no note as kept. If single-key, it shows its own outputs and the fee note's change as kept when the host asks for its transparent key, and otherwise shows the same values as not kept. That is the first exception in (c). The marked accounts depend on the bundle and the device's seed. All devices of a single-key account have one seed, and the members of a shared account need not, which is the second exception.

Of two single-key accounts of one seed, at least one is a guest, and the other's run computes its mark and shows it. ∎

The device does not notice a shared account beside a member's own account, or an account of a second seed. A user who retries from one of those is protected by insisting on the first try's input name, since each name appears in one tile only (rule 5).

*Proof of (d).* A guest's inputs are worth $`N_r=\mathsf{put}_r`$ plus its outputs, each of which is kept, empty or a line. Since $N_r\ge 0$, the guest takes no transparent value, so its own outputs may be shown as kept whatever $\mathsf{id}$ is.

Let $N$ be spends less outputs over the holder's tile, and let $\sum\mathsf{put}$ run over the guests. The ring balances (Lemma 3), so $N-w=v^{\mathsf{bal}}-\sum\mathsf{put}$. Thus the holder's notes satisfy

```math
\text{inputs}=\text{outputs outside }K+\Big(v(K)-\sum\mathsf{put}\Big)+w+v^{\mathsf{bal}}.
```

Of $w$ the holder gets back all but the fee, which is at most the cap. If the transparent inputs are worth $`v_{\mathsf{in}}`$, then $`v_{\mathsf{in}}+v^{\mathsf{bal}}`$ is the surplus plus the transparent outputs and *mints* (notes made in the clear), each kept or shown as a payout. Transparent keys sign only in the holder's run, which shows all of $`v_{\mathsf{in}}`$ as spent. That is an upper bound if some of those inputs belong to others.

Finally, no output is counted twice. Distinct accounts have disjoint tiles, since a group has one $`\mathsf{ak}_1`$, so their own outputs are distinct. By (b), the puts of any set of tiles sum to at most $v(K)$, and all of $K$ is on every screen. A txid is mined at most once (Theorem 1(e)). ∎

*Proof of (e).* Theorem 10(a) and (b) treat one output at a time. They read its note, its position, the address and one entry of the signed memo. A guest skips the two words of a common entry that are meant for the sender, but the payee's scan does not read them. So delivery holds, up to KEM failures, which for a common entry are on the randomness that the holder supplied. By rule 6 each output that a guest's screen shows as kept has an entry under the guest's outgoing key, so the guest's scan lists it, as in Theorem 10(a).

A group with one of the guest's spends lies in its tile, by (a) and (c), so its run checked every output there. Wallets read records only at inner addresses, and the device passes an output to such an address only as an own output. The only nonzero text on an own output there is the record. The commitment $\mathsf{cm}$ fixes the text, as in (c), so no other entry opens that output with a different one. The device computed that text from the values of (b) and a line that it showed by rule 4, so the put and the fingerprint are true. Each payment that the wallet lists from $[\mathsf{lo},\mathsf{hi})$ recomputes the $\mathsf{cm}$ of an output that the run showed. Conversely, a wallet lists a sent payment when the scan's trial under its outgoing key opens an entry, to an address that is not inner. For each line of its own tile the run recomputed the whole entry and found it in the memo (check [90] of the specification), with the two words that are masked under that key. Equal keys give equal masks, so the trial recovers what the device masked, its test of $\mathsf{cm}$ passes, and the wallet lists the line. Solo payers and holders find no record, since their own texts are 0.

Supply integrity is Theorem 1, which reads no authorization witness. ∎

Part (e) does not give a restored guest the first common payee's address, the later common payees, or a way to prove the payment to someone else, and it does not help if a fork has erased the memo entries of the guest's inputs. A holder's history lists the common outputs at their full value, rather than its put.

### Theorem U

*Proof.* The base ledger's theorems ask one thing of the transparent pool, rule N6: no nonzero $\mathsf{id}$ appears twice on a chain. That pool must also see that a negative $v^{\mathsf{bal}}$ is funded, and that the input's owner approves.

*Ids.* A draw's id is a value of the tagged SHA-256 that makes all ids. So it is nonzero, is not the id of an output or a mint, and fixes $(h,a)$. An input with such an id is therefore no unspent output, and only the bundle that the coinbase names may have it. A chain has one block $h$, whose coinbase names at most one txid, and the rule lets the block hold only one version of it. So N6 holds, and validators store nothing for it.

The induction of Theorem 1 then runs as before. Equal nonces in two bundles give one $\rho$, and so one source (Lemmas 3(b) and 4). That is a note spent twice, which the other half of the induction excludes without reading any id, or an id used twice, which N6 excludes. Minted notes have nonces under another tag. Theorems 1 to 3, 8(a), 8(b) and 9, and the privacy Theorems 6 and 12, use only N6 or the public verdicts of the transparent pool, so they apply as stated.

*Pruning.* Theorems 4 and 8(c) list the state from which a validator computes the shielded rules and the next anchor. A draw meets those rules like any other bundle, so the list stands. The draw rule itself reads only $h$ and the block. To undo the block, a validator lowers the counter below by what the block added, and it has no output to restore for the draw's input.

*Funding.* Validators count the value in the shielded pool, and we compare the state at the ends of blocks. A bundle lowers this counter by $v^{\mathsf{bal}}+\mathsf{fee}$, so the draw raises it by $a$, and each mint raises it by its value. In every transaction but the draw and the coinbase, $`v_{\mathsf{in}}+v^{\mathsf{bal}}`$ equals outputs, mints and surplus, with $v^{\mathsf{bal}}=0$ if there is no bundle. Over these transactions, the unspent transparent outputs and the counter together therefore fall by the fees and the surplus. The draw takes no output and makes none. The coinbase's outputs and mints, plus $a$, are at most the block's issuance, fees and surplus, and this one test guards issuance. Summing, the unspent outputs and the counter together grow by at most the issuance, and by exactly that if the miner takes all it may. The fixed payees come first, so $a$ is within the miner's share.

*Owner.* The txid that the coinbase names fixes the bundle, up to its anchor and epoch (Theorem 3(f), with fee 0). So naming it takes the place of the input's signature. ∎

Devices need not refuse draws, since their screens count $a$ as transparent value coming in. A copy of a draw on a fork is paid from that fork's reward. A reorganization voids drawn notes, as it does minted ones, and a restored miner does not recover the list of payees.

## Appendix B. Attacks on a model of the rules

[A small model](../../code/wallets/co-funded-bundles) implements rules 1 to 6 and the user's comparison. Its hashes, signatures and memo entries are ideal, and it has no anchors, nonce derivation or hosts. It also leaves out the two exceptions in Theorem S(c). Its screens omit kept values, a holder with change refuses a bundle that has transparent inputs unless it is asked to sign for them, and all members of a shared account see the same marks. The model reports a *loss* if value goes where the screens did not say, a payee misses a note, one account sees different screens, a user pays twice or in an unintended joint bundle, or a restored guest reads a wrong history.

Seven honest payments go through without loss. So do the 2,872 bundles that are accepted in a random search with malicious parties. We also wrote 40 attacks on our rules. None causes a loss under the full rules, and each does once certain checks are deleted. They show what the checks are for:

| Attack | Stopped by |
|-|-|
| Lie about another tile's sum or mark; pass off a thief's group as part of an honest tile; sign a range that is not a tile | Rule 1 |
| Show two members of a shared account different payees | $K$ in $\gamma$ (rule 1) |
| Have the holder sign under another device rule, beside a negative put | The new tag (rule 1), or rule 2 |
| Collect twice for one note; add a tile with a negative put | Rule 2 |
| Give one account two tiles; retry from another account of the seed | Rule 3 |
| List a common output twice, or in a guest's tile; give it no memo entry, or a wrong blinding word | Rule 4 |
| Have a guest sign transparent inputs; add a tile under a one-time key; match a retry by the name of $\mathsf{id}$ | Rule 5 |
| Omit the record beside an input; plant a false record or payment in a guest's history | Rule 6 |
| Put value in an unused slot; understate the number of groups | The action statements |
| Change the put, payee, account, fee cap or payout; turn a solo payment into a joint one | The user |

Some checks overlap. Three can each be deleted alone without any of these attacks succeeding: the test of the signer's own put, the refusal of one-time keys, and the user's comparison of the role.

## Appendix C. Related work, device costs and Lean

**Related work.** A hardware wallet that co-signs a Bitcoin transaction must also recognize its own inputs among those of others. SLIP-19 gives it proofs of ownership for this, which our marks resemble. Zcash has a format for building a transaction among several parties, the partially created Zcash transaction (PCZT), and has shielded coinbase outputs in ZIP 213. [Qian et al.](https://eprint.iacr.org/2026/2037) construct collaborative payments to Bitcoin's silent-payment addresses.

These notes have other routes to a joint payment. In §1 of [the recursive ledger's supplement](../systems/recursive-pruned-ledger-privacy.md), each output commits to a list of shares. [Joint payments with session memory](session-memory-joint-payments.md) treats the cell design, which builds transactions from identical two-action cells. In [the segmented proof](segmented-hash-proof.md), several owners fill in a single proof.

**Device costs.** [We count](../../code/wallets/co-funded-bundles/costs.py) 12 hash calls for each group of another account, 24 for the marks on each guest tile, 42 once for the viewing secrets of the seed's other accounts, and about 100 and one encapsulation for each common output that a guest is shown. In [the design's firmware](../../code/systems/recursive-design-specification/firmware.out), an encapsulation with the hashes of its payee takes 1.8 million cycles, or 0.6% of the 317 million for a whole approval. The same script counts the bytes of a request.

**Lean.** [The Lean files](../../lean/wallets/co-funded-bundles) prove the arithmetic and counting of Appendix A, taking as given that all parties open the hashes alike. For Theorem S they assume bounds on the nets, $v(K)$, $w$ and $v^{\mathsf{bal}}$ that rule out overflow modulo $2^{64}$, and show that values below $2^{51}$ and 4,095 actions meet them (`sizes`). Then, if the running sums form the ring and the puts pass the unsigned comparison, each guest's put is its true net and, with the transparent part balanced, the holder's equation holds (`puts_and_holder`), $v(K)$ covers the puts of any set of tiles (`cover`), and marks leave an account one tile (`one_seat`). For Theorem U, they prove that a draw's id is used once if ids of outputs are and a block has at most one draw, which names its height (`ids_once`), and that the funding sum grows by at most the issuance if the transactions balance and the coinbase takes at most what it may (`funding`). Hashes, memos, signatures and the connection to the two ledgers are argued on paper. The design's own Lean proofs use the solo bundle's tag in $\gamma$, treat shared accounts on whole ranges only, and have no draws.
