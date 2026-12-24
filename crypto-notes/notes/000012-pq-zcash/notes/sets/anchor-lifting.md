# Hiding a payment's anchor without recursion

A shielded payment proves that its inputs are in the tree of all notes as it stood at some recent height, its *anchor*. A public anchor dates the payment: one that was proved on Monday and mined on Wednesday stands out among those proved a minute ago. [Tachyon](../../01-tachyon.md) uses recursion to let [anyone move a proof to a newer anchor](../../goals.md#r26), which we call *lifting*. Our [logged design](../systems/logged-design.md) gives that up. It keeps a few digests of every proof on chain, so that validators derive the challenges and no circuit calls a random oracle, and its anchors are public. Can it hide them?

It can, by using those digests. Each payment commits to its anchor inside its first digest. One more proof per block, the *lift proof*, shows that every digest on a list commits to some anchor of the last few days. That takes six hash calls per payment and verifies no proof. Our prototype proves 1,024 digests in 0.27 seconds, with a proof of 127 kB that stays off chain. In a full block, where a payment has 902–946 on-chain bytes before its memos, we compute that the lift adds fewer than three.

We prove that the ledger stays safe (Theorem L1), and that the chain hides an anchor up to a public window and its position relative to the epoch boundaries (Theorem L3). The proofs are for classical attackers, ideal oracles and correct circuits.

This gives less than Tachyon's lift. It makes only one hop, it does not extend a payment's life, and the lifter needs a 34-byte secret that reveals the anchor, so everyone who handles that secret must be honest. Sections 8 and 9 use the same device to save bytes and the block prover's time.

## 1. The idea

Take a block at height 5,000 with three payments, whose anchors are 4,989, 4,988 and 2,700. Anyone can see that the third is two days old.

Instead of showing its anchor $l$, let each wallet hash it with the note tree's root $rt$ and a salt $sl$, and hang the result under the first digest $d_1$ of its proof:

```math
ca=H_{\mathrm{ac}}(sl,rt;l),\qquad d_1=[H_{\mathrm{af}}(ot,ca;\text{nonce})]_{62}.
```

Here $`H_{\mathrm{tag}}(y,y';i)`$ is one hash call on two 64-byte words and a number, $`[\cdot]_{62}`$ keeps the first 62 bytes, and $ot$ commits to the rest of the proof's first message. The wallet's proof now says only that its inputs lie under the root inside $ca$. That could be the root of a tree of notes that the wallet made up.

So the wallet gives its salt and anchor to whoever proves the block. That prover makes one zero-knowledge proof for all three payments: each of these digests opens to one of the true roots between heights 976 and 4,990. Per payment, the proof checks the two hash calls above and a short Merkle path in a tree over those roots.

The wallet's proof and the lift proof meet only in $d_1$, which was on chain anyway. Neither verifies the other. If their witnesses disagreed about the root, they would give a hash collision.

### The logged design in brief

We use the notation of [the logged ledger's theorems](../systems/logged-ledger-theorems.md), which we call the main page: clauses 1–6 of the proved relation, rules V1–V12 of the validator V, Theorems M, A and B, and steps (i)–(v) of the proof of A. Its supplements contain [S1–S5](../systems/logged-ledger-theorems-soundness.md), [S6–S8 with Lemma 3](../systems/logged-ledger-theorems-pruning.md), and [S9–S11](../systems/logged-ledger-theorems-stages.md).

**Payments.** A transaction is a *bundle* of *actions*, each with an input note and an output note. An input is either *real* or a *dummy* of no value. The actions pair off into a *ring* of $C$ *groups*, numbered by $g$, each with its own *group proof*. A proof's *type* fixes its circuit and parameters. Up to eight groups, an *octet*, share one *stub*, the list of digests $d_1,d_2,\ldots$ that stays on chain. The rest of a proof, its *body*, stays off chain. A payment with two inputs and two outputs is a single group. Proofs read the bundle's *core*, which omits signatures and hashes the memos, through a digest $nx$.

The user approves a *plan*, the payment laid out in full, on a signing device. The computer that drives the device, the *host*, makes the group proofs. It derives their randomness from a key $ck_1$, by querying the random oracle $G$ on its own key $hk$, fresh bytes $fr'$, the statement and the witnesses. A bundle with its proofs is a *release*.

**Time.** Anchor $l$ has root $rt_l$, and may be cited at heights $`l\le h<l+\Lambda`$, where $\Lambda=4096$ blocks, or 3.6 days. Block $h$ lies in *epoch* $\mathrm{ep}(h)=\lfloor h/E\rfloor$, where $E=2^{15}$. A note has a different nullifier in each epoch, and a spend inserts the current one in the set $`\mathcal{N}_{\mathrm{ep}(h)}`$. An anchor's *index* $e$ is the epoch as it stood $\gamma=512$ blocks earlier. A bundle proves that its inputs were unspent before epoch $e$, against a history with digest $hist_e$, and shows their nullifiers $nf^0$ for epoch $e$. If it could be mined in the next epoch, its bit $p$ is 1 and it shows that epoch's nullifiers $nf^1$ too.

**Blocks.** A *block prover* covers a block with *block proofs*, each of which proves a list of *items*. In the design's *first stage*, every group has a *full item*. This runs the verifier, Check, on the group's *content*: its group proof and any approval proof from a device. It also runs a test, Tie, that matches the bundle with the group's *ports*, the values that its proof shares off chain.

In the *second stage*, anyone may merge contents into the *slots* of a tree of merge proofs. A slot can later be *cut*, leaving a digest, and is *live* until then. The block proof has a *top item* for the root of the tree, and a small *head item* for each merged group. That item hashes the group's *head*, its ports and a short path, up to $d_1$, a test called Open, and then runs Tie.

**Theorems.** Theorem M extracts witnesses, by rewinding, from the proofs that a reduction *selects*. They must be *untouched*, that is, not simulated. A hash call is *clear* if the reduction knows it without rewinding, as it knows the calls of V and of items. Theorem A then bounds the probability that value is created, a note is spent twice or stolen, an output is lost, a mined payment departs from what was approved (Dev), or an approved payment cannot be completed (Frz). Its basic error term is $\varepsilon_0$. Theorem B concerns privacy.

## 2. The lift

The hash tags ac, af and wn are new. Nonces and $l$ have 32 bits, and the dot in $G(y,\cdot)$ is a domain separator used nowhere else. The first stage needs two further changes, given in Section 6.

**Bundle.** The core drops $l$. V used to compute $e$ and $p$ from it, so the core now shows $e\bmod 2$ and $p$. An honest host takes those of its anchor, and in the security games they are arguments of Release and Frz. Put $nx=G(\text{core},e)$.

Two releases of one plan at different anchors could now have the same core, and their octets could be mixed. So if $C>8$, the core gains a 16-byte field. It is an answer of $G$, under a domain separator of its own, on all that $ck_1$ reads except the field itself. That includes $hk$, $fr'$, $l$ and $rt$. The rules of the transparent pool, which holds the public coins, do not read the field.

**Rule V2′** replaces V2, and V1's rule on $e$ and $p$. At height $h$, V requires that $e\ge 0$ be at most the index of anchor $h$, and that

```math
h<(e+1)E+\gamma+\Lambda-1,\qquad\mathrm{ep}(h)\le e+p.
```

So $e$ is $\mathrm{ep}(h)$ or one less, and its parity says which. The proof's type is the least one with capacity for $K\ge e$ past epochs. The statement is $x=(\text{core},e,hist_e)$, and V still supplies all public roots and tables itself.

**Group.** The witness gains $rt$, $l$ and the 32-byte salt $sl=G(tl,\cdot)$. Clause 1 computes a new port $ca=H_{\mathrm{ac}}(sl,rt;l)$ from these three values, and proves membership under this $rt$. Clause 3 compares this $l$ with $`l_{\max}`$, the last anchor that the user approved. In Check and Open, the first round's path ends in the call af of Section 1, where $ot$ is the root of the octet's tree. So heads gain $ca$, as does $\tau_1$, the data that the first round hashes.

The 32-byte key $tl$, one per octet, is derived from $ck_1$. For that reason $ck_1$ reads the witnesses without $sl$, as it does without the key $ke$ that encrypts them in the first stage, and a witness lent to an outside prover omits both. The *slip* $(tl,l)$ is the lifter's secret. It has 34 bytes, two of them for a residue of $l$. It travels beside the head, and the release's identifier $wid$ does not cover it.

Other digests have 60 bytes. We give $d_1$ two more because it will be compared with an extracted witness, and Theorem M pays for such collisions at 62 bytes.

**Window.** A window is a pair $(lo,hi)$ with $16\mid lo$ and $`0\le lo\le hi<lo+4096`$. V lists $`rt_{lo},\ldots,rt_{hi}`$, fills the list to 4,096 entries with *pads* (constant outputs under the tag pp), and hashes it up four levels under wn. The resulting 256 words are the window's *table* $tb$.

**Lift proof.** Its statement $x$ is $lo$, $hi$, $G(tb)$ and a list of up to 1,024 digests $d_1$. Each digest has a *line* in the circuit, which checks that:

1. a call af has the digest as its output;
2. a call ac on $sl,rt,l$ has as its output the $ca$ of that call;
3. four calls wn lead from $rt$ to word $\iota$ of the table, which is chosen by a one-hot vector of parity 1;
4. $l$ is $lo+16\iota$ plus the position given by the four bits of that path.

The lift proof is a new type in the group's proof system, compiled like a group proof with $G(x)$ for $nx$ and $g=0$, and with no head, history or approval proof. It comes in sizes of 512 and 1,024 lines, and V checks that the type is a current one and has room for all the digests. V fills each spare line with the digest that it computes itself from $rt_{lo}$, $l=lo$ and zeros for $sl$, $ot$ and the nonce.

The prover has no randomness of its own. Its seed is the XOR, over the lines $\kappa$ that are not spare, of $`G(tl_{\kappa},\cdot,\kappa,\mathrm{ty},\text{build},G(x))`$, where ty is the proof's type and the build names the prover's program. The seed is thus secret as long as one slip is.

**Rule V6′** is added to V6, and so to S6's tests on relayed proofs. It is checked at the height $h$ of each octet.

- An octet is either *unlifted*, or *backed* by at least one line of a live lift proof. The block declares the backing. A line backs at most one octet, and V itself writes that octet's $d_1$ into the line.
- An unlifted octet shows $l\bmod 2^{15}$, with $`l\le h<l+\Lambda`$. The item of its first group makes the *anchor check*: the port $ca$ is the output of ac on $sl$, V's own $rt_l$ and the whole $l$.
- Every full item contains this call. A public bit, set by V, switches the anchor check on, and when it is off the circuit forces the call's salt, root and $l$ to 0. Head items get two more types for it.
- Every live lift proof has $`hi\le h<lo+\Lambda`$ and backs an octet. It fills a live slot of size 8 on a live path to a top item, or else is a full item. It counts as a content in V5, V7, Theorem M and S6. It does not in V6, so it has no head item and may appear more than once.
- A line that is not spare and backs nothing is *dead*, as when its payment has been cut. The block shows its 62 bytes so that V can rebuild the statement, and V never compares them with stubs.
- A block proof's initial hash (step 0 of S4) covers the roots, tables and lists. V10 caps a block at 64 lift proofs and 256 dead lines.

**Honest block provers** keep the digests in the order of their list. They take $hi$ ten blocks below the tip, and the least $lo$ that leaves the proof 64 blocks of life. A bundle whose anchor is outside that window goes unlifted or waits.

The lift changes the ports and V2, which the upgrades of Lemma S6.4 may not do. So it must be there from genesis, unless that lemma is widened.

**Conventions,** here and in Sections 8 and 9. A listed hash call is a constraint: its inputs and output are the words so named elsewhere in that proof, item or statement. Numbers are unsigned and range-checked, and equations between them hold in the integers. V builds each statement, whose digest enters every oracle query of its proof. V also sets each public bit, type and size, and refuses counts that do not fit. Spare lines and inputs hold V's constants, and a cached verdict is keyed by the type and all the bytes read.

**Assumptions.** The [logged design's assumptions](../systems/logged-design-premises.md) apply, read on this page's rules. In the one on encodings, a core drops the anchor and sets $p$ itself. A group's digests may have up to 62 bytes, and the dates of upgrades are fixed in advance. Under every upgrade, the proof types are those that the list names, changed only as stated here, and the new ones that we define. Merge proofs gain kinds of slot, and block proofs gain programs within S4's table of shapes. The new types take a group proof's parameters, with at most three fewer *grinding bits*, the proof of work on each challenge. We extend to all new and changed circuits the assumptions that circuits are correct, that the lemmas used are applied within their ranges, that proofs are complete, and that the proofs that hold secrets are zero-knowledge.

## 3. Safety

Nothing now forces the epoch index $e$ to be that of the hidden anchor. It turns out not to matter. To rule out double spends, the proof of Theorem A needs only that the root is a true one from no later than the spend, and that $e$ and $p$ suit the block, which V2′ checks directly.

**Theorem L1 (safety).** Assume Theorems M and A with their hypotheses. In particular, let the new proof type and items have correct circuits, and meet the knowledge hypothesis (K), the hypothesis (N) on merge proofs and the hypothesis (EQ) on items. On chains that follow these rules from block 0, Theorem A(a)–(d), Lemma 3 (pruning) and Proposition S6.2 (restoring from a seed) hold with the same bounds, the error $\varepsilon_0$ being that from Theorem M over all admitted types. The sharper bound that A(a) takes from Lemma S9.2 is left out. They are read with three changes.

- In Dev, "$`l>l_{\max}`$" becomes "mined at $`h\ge l_{\max}+\Lambda`$".
- In Frz, the game's own bundle goes unlifted. Its whole $l$ must be citable in the next block, and its whole $e$ and $p$ must pass V2′ there.
- In S6.2, a block "may cite" an anchor only if the anchor's $e$ and $p$ pass V2′ and the rules of S6.4.

Lemma S6.4(a) holds too, apart from its claims about S6.1 and S6.3, for upgrades at given, increasing heights. They must keep the ends of epochs, $\gamma$, $\Lambda$, the note tree's depth and classes of leaves, the room of V10, the rules of Section 2 and the 62 bytes of $d_1$.

The first change weakens the guarantee: the user is now promised only the deadline that $`l\le l_{\max}`$ implies.

*Proof.* We follow the proof of Theorem A, which applies Theorem M once and selects all groups. Step 3 of M's proof stands, since $\tau_1$ contains $ca$ and the call af just ends the path to $d_1$. We count $G(tb)$ among M's pointers, the oracle answers that later queries quote. We also select each lift proof, at its first stub. Later copies share its first query $q_1$, and so its statement and table. The selected groups are still distinct, because a repeated statement shows a nullifier already inserted in a set that V2′ keeps in use.

Take the extracted witnesses, and suppose that no two distinct hash calls agree on 62 bytes. One new step precedes (i)–(v).

*Step (0): real inputs lie under a true root.* Take a group of a backed octet, mined at height $h$. Its head and the line both call af with output $d_1$, so they have the same $ca$. The line and the group's witness both call ac with output $ca$, so they have the same $(rt,l)$. Now descend from V's word $\iota$ along the line's path. Either $rt=rt_l$ with $lo\le l\le hi$, or $l>hi$ and $rt$ is a pad. No path of the note tree ends in a pad, since the tags differ, so in that case the group has no real input. In an unlifted octet all heads share $ca$ through af, and the item's clear call takes the place of the line. In every case $`h<l+\Lambda`$, and real inputs are leaves of blocks below $h$.

So step (i) descends from a true root, and a note created in epoch $\beta$ has its nullifier inserted in an epoch $\mathrm{ep}(h)\ge\beta$. By V2′ the epochs below $e$ are closed, V still holds $`\mathcal{N}_e`$ and $`\mathcal{N}_{e+p}`$, and $\mathrm{ep}(h)\le e+p$. That is all that step (iii), on double spends, needs to know about time. Steps (ii), (iv) and (v) read no anchor, and clause 3 gives $`h<l_{\max}+\Lambda`$. In Frz and S6.2 the game's bundle goes unlifted, V recovers its $l$ and $e$ from their residues, and the lines that come with the block's other bundles back only their octets.

For Lemma 3, all live windows and unlifted anchors lie above $h-\Lambda$, and V2′ contains the lemma's bound on $`\mathcal{N}_e`$. For S6.4, step (0) reads a window only at the octet's own height, and such an upgrade moves no root, index or lifetime. ∎

Theorem M charges each round of an octet eight times, once for each statement that the stub may serve ($c'=8$), and a lift proof once. That factor pays for three fewer grinding bits. By Lemma Sz of [the supplement on hiding](../zero-knowledge/logged-design-hiding-proofs.md), S10's round errors hold for circuits of up to 122,880 rows that pass the checks of Lemma S2.1, and the lift's has at most 32,384. If the new circuits have at most those errors, Theorem M gives supply integrity the same 117 bits in the first stage and 111 in the second as without the lift. These figures use the main page's capped reading, in which a collision on 60 bytes or more costs $2^{240}$. Without the lift, the sharper Lemma S9.2 raises 117 to 120. We expect it to carry over, with a lift proof counted as an octet of one group. The leading term of that lemma has no factor 8, so there a lift proof has to grind as much as a group proof. The lift circuit is as critical as the wallet's, since a bug in either could create money.

**New validators and other upgrades (sketch).** A validator that joins late (S6.3) must test each window and unlifted anchor at the height of its octet, and not at the tip. Otherwise an old block could spend a note from a later epoch, and insert the nullifier in a set that a second spend never examines. An upgrade at height $h_0$ that changes the timing also needs conditions like those of S6.4(b). We ask that $\Lambda\le 2^{15}$ and $e\ge\mathrm{ep}(h_0-1)$. Each unlifted anchor, and each anchor of a window, must be at least $h_0$ or else, at an unchanged tree depth, citable at $h_0$ under all earlier rules.

**Merging and cutting (sketch).** The operations of S6.1 should survive too. Joining two sets of proofs keeps every octet backed, since one line suffices. A cut turns lines dead and leaves the lift proof's statement as it was. A lift proof fails when it expires, when the chain forks below $hi$, or when it has too many dead lines. It is then cut, and each bundle left without backing goes unlifted if its slips are at hand and still valid, and is cut otherwise. Lift proofs that back nothing are cut last. For liveness (S6.5), a miner who has a valid release and its slips can mine it unlifted.

### Paying once

A wallet that has lost its files avoids paying a debt twice by waiting until its old payments have expired (Theorem S7.4). This rests on Lemma S7.2, by which nobody else can prove a private payment again at a newer anchor. A lift must not undo that. Below, a group's *descriptor* $a_g$ is the public 32-byte hash of its port $B_g$, which commits to the group's share of the plan. As on the main page, $T$ is the total work, $d$ is the digest width in bytes, and $\mathsf{prf}$ is the advantage against $H$ as a PRF.

**Lemma L2 (a lift adds no life).** Take the hypotheses of Theorem L1 and Lemma S7.2, and a plan that is not a deposit by the ring route of S6. Let it be private in the sense of S7.2, except that anyone may see its slips. On any list of valid chains, an $a_g$ of this plan appears as a descriptor only with the core, $hist$ and $d_1$ of a release by its host, or by a copy of the host, whose root $rt_l$ is on that chain and has not expired. The $d_1$ may come from any nonce that the host tried. With $N_c$ releases of this plan, the error is

```math
\varepsilon_0+14\,\mathsf{prf}+T^2(2^{2-8d}+2^{-251})+N_c^22^{-128},
```

and one more $\mathsf{prf}$ in the first stage (S9.1). The last term pays for a repeated 16-byte field, and is absent if $C\le 8$.

*Proof.* Run the game hops of S7.2, which simulate the host's octets and plant a uniform word in place of $B_g$. The 16-byte field becomes uniform along with $ck_1$. So do the keys $tl$, which are answers of $G$ on $ck_1$ under a role of their own. They tell nothing about the prover's tape, the key of its digests or the blinds in $B_g$, and the simulator takes $ca$ as a port. So the hops stand when $tl$, $sl$ and $l$ are known. The call af is one more step keyed by a prefix, so *stale* tries, whose first digest was queried before or repeats, cost $`10\,\mathsf{prf}`$ in place of 8.

Take the first bundle that contradicts the claim. If its octet's first query is that of no try, the octet is untouched, and its witness computes the planted $B_g$, a collision as in S7.2. Otherwise, select the lift proof that backs it, which is untouched since only octets are simulated, or read the item's clear call if it is unlifted. Run step (0) against the host's own calls of af and ac. Every try has the release's $ot$ and $ca$, and the release's root is no pad, so it is the chain's $rt_l$ and has not expired. Unless the 16-byte field repeats, it puts all the bundle's octets in one release. ∎

Lemma S7.3 and Theorem S7.4 follow, with Lemma L2 and its error in place of Lemma S7.2, and with A(b) read as in Theorem L1. In S7.4, $N_c$ counts the releases of both plans, and Lemma L2 puts the root of the retried payment on the chain. Step (0) and clause 3 give $`h<l+\Lambda\le l_{\max}+\Lambda`$, so the wait is still $2048+\Lambda$ blocks, or 5.3 days.

## 4. Hiding

We prove hiding in the left-or-right sense: two runs that differ only in their anchors look alike. Call a release *protected* if the adversary never sees its $hk$, or else never sees its uniform $fr'$; if it is never unlifted, even in an orphaned block; if it is not lent to an outside prover; and if its slips reach only honest code.

**Theorem L3 (hiding).** Take the hypotheses of Theorem B, and let the lift proof have the zero-knowledge property (Z1). Let two runs differ only in the $l$ and $rt$ of protected releases. Match the releases of the two runs by their *symbols*, the abstract names that Theorem B's model uses in place of their bytes, and let the runs agree in:

- each $e$ and $p$, which releases repeat, and the jobs lent to outside provers;
- the windows and lists, and the sets and shapes of published merges;
- the verdicts on blocks, and whether each honest release, lift and test of a slip succeeds.

The adversary names both anchors when it asks for a release, adaptively and for any number of releases. Only the releases with two different anchors must stay protected, and any other may be unlifted or exposed at any time. The game tests each move on both anchors, and ends with a fixed output at the first move that would leave a release with two different anchors unprotected or break one of these conditions.

Then a classical adversary distinguishes the runs with advantage at most $`2(4\,\mathsf{prf}+\mathsf{stale}+T/W^{*}+T/W_d+T^22^{-251})`$, where $`\mathsf{stale}=10\,\mathsf{prf}+T^22^{2-8d}`$, and $`W^{*}`$ and $W_d$ are the work factors for collisions of $H$ on 62 and on $d$ bytes.

*Proof.* We take each run to the same game in five steps. They change only the releases with two different anchors, which are the protected ones from here on, and the lift proofs that list them. Everything else stays real.

1. Unless an oracle query contains a hidden key, the $ck_1$ of each distinct protected release is uniform. So are its $tl$, its prover's randomness and the key of its digests, and so is its 16-byte field, which is keyed by $hk$ and $fr'$. The slip stays hidden, so $sl$ is uniform too.
2. If a lift proof has a protected line, its seed has a uniform term, which is new for each statement and build. The statement fixes the witness, unless two calls af, ac or wn agree on 62 bytes. Honest lifters would make both calls in the run, so this costs $`T/W^{*}`$. Otherwise the same randomness never serves two statements or two witnesses.
3. Simulate the protected octets from their statements and ports, and these lift proofs from their statements (in the first stage, and their ports). Each distinct proof is simulated once, when it is made. This is game hop (3) of S8. It uses (Z1), and costs $\mathsf{prf}$ on the salts of the proofs' columns, and $\mathsf{stale}$.
4. In the first stage, the encrypted witnesses $tg,ce$ of both kinds of proof now become uniform ($\mathsf{prf}$ under $ke$), a lift proof deriving its salt $\nu$ and key $ke$ from its seed.
5. In either stage, $sl$ now occurs only as the prefix of the call ac, in $ca$ and in honest tests of slips. So $ca$ becomes uniform ($\mathsf{prf}$).

The other ports depend on $e$ and $p$, and not on $l$. The items of protected octets have the anchor check off, so merge proofs and block proofs are functions of simulated bytes (S4.3(c)). Devices never read $l$. What remains is the outcomes of honest tests, which agree by hypothesis. So the last games are equal.

It remains to add up. The term $\mathsf{prf}$ is an advantage under up to $T$ keys, so a hop pays it once for all octets and lift proofs together. The same holds for the shadow keys behind $\mathsf{stale}$, where a lift proof's first digest takes four calls and an octet's five. Beside $\mathsf{stale}$ we paid $\mathsf{prf}$ four times: to expand the provers' randomness from its keys in steps 1 and 2, and under the salts, $ke$ and $sl$. The other costs are $`T/W^{*}`$ in step 2, $T/W_d$ for two nonces with one digest, and $T^22^{-251}$ for guessed or repeated keys and failed nonces. Each of the two runs pays the sum once. ∎

The proof uses neither soundness nor Theorem B's simulator. Memos, addresses and approvals do not depend on the anchor and stay real, so the bound has none of Theorem B's terms for the KEM, for AES or for repeated 16-byte values. With the main page's work factors and its ideal value $T^22^{-256}$ for $\mathsf{prf}$, the bound is about $`2(14+32)\,T^22^{-256}`$, which reaches 1/2 at $T=2^{124}$.

**Later quantum readers (sketch).** Let the oracles be ideal, and let the adversary be classical up to its last move and then run a quantum reader, with $Q$ queries in $D$ layers, as in Theorem S7.5. The game tests the reader's classical calls as it tests moves. Stale tries, the collisions of step 2 and the programming in step 3 belong to the classical phase. So the reader changes the bound in two ways only. The term $\mathsf{prf}$ is taken in reading (Lt) of S7. And if honest parties call $G$ under at most $C_k$ hidden keys, Lemma P1 of [the quantum privacy reductions](../quantum-proofs/quantum-ledger-privacy.md) hides them from the reader at a cost of $4DQC_k2^{-256}$ in each run, or $8DQC_k2^{-256}$ in all. These keys now include each unseen $fr'$, each $tl$ and each lift proof's seed.

**What still shows.** A reader of the chain learns the window. From $e$ and $p$, the reader learns on which side of two heights per epoch the anchor lies, and an upgrade adds another such height. An earlier trace of the same stub, in an orphaned block, a dead line or a cut slot, bounds the anchor from above. A reorganization shows on which side of the fork the anchor lies, since only a payment anchored below the fork survives without being proved again. A payment mined in the lane that S6.5 reserves for omitted payments has visibly waited. A transparent part stays public: the blocks that made its coins bound a default anchor from below, and the expiry that signed coins need (C4 of S6) dates the plan if it is set from the tip. The lists and merge trees stay visible. So do unlifted anchors, which under our honest policy are those above $hi$ or in the last 64–80 blocks of their life.

Whoever holds the slip, normally the relays and the block prover, learns $l$ exactly. A malicious or lazy lifter can put it on chain by leaving the octet unlifted, or narrow it to 16 blocks by choosing the window. A lifter known to take $hi=l$ shows $l$ exactly. The key $hk$ derives from the account's *viewing root*, the secret behind its viewing keys. So Theorem L3 applies against a holder of that root only if $fr'$ is uniform and unseen.

**Simulation (sketch).** Theorem B, whose own proof is a sketch, aims higher: it simulates the adversary's whole view from a listed leak. To extend it, we would add a move Lift to its ideal functionality. A release could be marked *shut*, meaning that it is never unlifted and only honest lifters read its slip, and the mark would enter $ck_1$ and the 16-byte field. A shut release would leak $e$, $p$, windows and lists in place of $l$ and $rt$. Whether a lift succeeds must count as revealed, since an adversary who can try 12 windows of its choice finds $l$ by binary search. The proof is open.

**How much is gained?** An ordinary payment's anchor tells little in the first place. In [a simulation](../../code/sets/anchor-lifting/wait_bits.py) of the logged design's default wallet, with block templates 15–45 seconds old, $h-l$ has 0.8–1.5 bits of entropy. Wallets could simply round their anchors down to a multiple of 8. That leaves 0.1–0.2 bit, and costs only a mean wait of 3.5 more blocks, or 4.4 minutes, before a fresh note can be spent. The lift removes that remainder, but its real gain is for late payments, whose rounded anchors still show up to $\log_2(4096/8)=9$ bits. They no longer have to be proved again to look fresh.

## 5. Lifting among strangers

Whoever holds the slips of a batch can lift it once and throw the slips away. Later holders then see only its list and window, as the chain will. They carry the lift proof with the batch, and cannot replace it if it fails. Theorem L1 covers this use, and so does Theorem L3 if all who held the slips are honest.

Getting the slips to the lifter is the weak point. If they are gossiped with the payments, one listening node logs them all, and Theorem L3 says nothing. Our studies of [relay in the logged design](../wallets/pool-relay-flooding.md) and of [relaying merged proofs](../wallets/merged-proof-relay.md) give no rule for slips or lift proofs.

We offer two ideas without proof. A wallet could give relays a lift proof of its own, and encrypt its slip to the block provers, at one KEM ciphertext per key. And lift proofs could themselves be lifted, which would allow any number of hops but show their count.

## 6. The first stage against quantum attackers (sketch)

Two features of the first stage serve only its bound against quantum attackers (S9), which is itself partly a sketch. Each group proof carries its witness encrypted (clause 6), under a key $ke$ that the prover keeps secret and the extractor recovers. And each statement includes $zid_l$, a digest of the notes below the anchor and of the nullifiers of the epochs below $e$. That digest would give the anchor away, so the first stage's rules change as follows.

- In place of $zid_l$, $nx$ covers a 32-byte digest of only the nullifiers of the epochs below $e$. The encrypted witness gains $sl$, $rt$, $l$ and both inputs' Merkle paths, 5.2 kB in all. The port $ca$ also enters the group's own first hash $`\hat{d}_1`$.
- The lift proof's statement gains a digest of the notes at anchor $hi$. The proof encrypts each line's $(sl,l,ot,\text{nonce})$ by clause 6, in 104 bytes, with its key laid out as S9 requires. At 1,024 lines [our prototype](../../code/sets/anchor-lifting/lift-proof) then has 241 kB, and [takes](../../code/sets/anchor-lifting/times.out) 0.30 seconds to make and 2,061 hash calls to check.

The argument of Theorem S9.6 should then go through, with lift proofs counted among the groups. Step (0) runs on the decrypted witnesses, and adds one collision finder on 62 bytes. If so, the bound hardly moves. Let lift proofs grind as much as group proofs. In a block at the caps of V10, the longer ciphertexts and 64 lift proofs [add](../../code/sets/anchor-lifting/lift_price.out) 3.1% to the hash calls that are checked and 1.0% to the rows that are proved, so we let the honest work that the reduction reruns grow by 4%. [We compute](../../code/zero-knowledge/logged-design-hiding-proofs/quantum_bits.py), for ideal oracles and with S9's ideal values for $H$ and AES, that the bound reaches 1/2 at $2^{63.7}$ quantum queries for supply integrity and at $2^{60.7}$ for theft, as it does without the lift. Both figures leave out the time spent on approvals, scans and mining, and S9 shows that enough such work makes the bound vacuous. The second is for $2^{44}$ approvals, and leaves out the KEM's failures.

## 7. The price of the lift

We [built the lift proof](../../code/sets/anchor-lifting/lift-proof) on the group proof's prover, with the same parameters. A line takes 26 rows of the circuit. On one core of a Xeon 8488C, [it takes](../../code/sets/anchor-lifting/times.out) 0.27 seconds to prove 1,024 lines and 0.22 seconds to prove 512, of which about 0.15 is grinding in both cases. The proofs have 127 and 110 kB, and are checked in 2 ms. Like a group proof, a lift proof stays off chain. What the chain pays for is its stub, its slot or item, and a slightly larger block proof.

The table gives S10's on-chain bytes per payment, and the changes that [we compute](../../code/sets/anchor-lifting/lift_price.py) from [a model of block proof sizes](../../code/shared/logged-design), which is fitted to measured lengths. Memos add 0.9 to 1.7 kB throughout, depending on the ML-KEM set. The second stage's rows take the best case, in which one party merges all the payments; with one merger for every four payments, S10 [has](../../code/systems/logged-design/bytes/tables.out) 1,030 bytes in place of 902. A *pulled top* is a finished merge tree that the block prover takes from someone else.

| Payments per block | 910 | 75 | 16 | 1 |
|-|-|-|-|-|
| Second stage, without the lift | 902 | 1,230 | 2,380 | 23,100 |
| Lifted, in the block prover's own tree | +2.4 | +12 | +54 | +970 |
| Lifted, on a pulled top | +2.4 | +18 | +67 | +970 |
| Left unlifted | +3.8 | +12 | +8 | +3 |
| First stage, without the lift | 946 | 1,615 | 3,602 | 26,300 |
| Lifted | +2.4 | +17 | +85 | +5,900 |
| Left unlifted | +3.6 | +8 | +13 | +320 |

Each column needs one lift proof. In the first stage it is a class of its own in the block proof, and besides its hash calls it adds entries to the inner products in step 2 of S4. If it has no more products than a group's item, that is at most one more round and three more field elements at each of four depths, and we charge 328 bytes for them. In [measured block proofs](../../code/systems/logged-design/chain/run_times.out), what such a class adds beyond its calls is within the spread of single proofs.

In a full block, lifting costs slightly fewer bytes than leaving every payment unlifted, since an unlifted octet pays for its anchor and its anchor check. Leaving them unlifted is smaller in small blocks: below about 70 payments in the block prover's own tree, 175 on a pulled top, and 400 in the first stage. It is also always faster. Take a block prover who receives the payments already merged, and the measured times of [merge proofs](../../code/systems/logged-design/chain/times.out) and [block proofs](../../code/sets/anchor-lifting/block_times.out) on the same processor. We compute that making and merging the lift proof adds 15% to its work in a full block, and doubles it at 75 payments. The call af in every head adds 8% and 4% to the block proof's hash calls, lifted or not. Nobody is paid to lift, so the privacy depends on the block provers' good will.

## 8. Showing the second nullifier late

A salted port can also save bytes. About 14% of anchors have $p=1$, so their bundles show two nullifiers per input. Yet the second is needed only if the bundle is actually mined in the next epoch, $\mathrm{ep}(h)=e+1$. We then say that the bundle stands at the *seam*. So let a group commit to its second nullifiers, and open them only there.

On chain a nullifier is a *name*: the 32-byte hash, under the tag nm, of a 64-byte port. The ports $y_0^0,y_1^0$ give a group's nullifiers $nf^0$, and $y_0^1,y_1^1$ give $nf^1$. We now always compute the second pair, and replace it by one port $yc$, a hash of $sy\Vert y_0^1\Vert y_1^1$ under a new tag. The salt $sy$ is derived from the plan's key $ck_0$, together with $e$, $g$, $p$ and the counter $tr$ that picks a dummy input's nullifier.

- $nf^1$ leaves the core and $wid$, and is shown beside the core at the seam only. There V sets a *seam bit*, which makes every item of the bundle open $yc$ and makes Tie check the names of the $y_j^1$. V then tests them against $`\mathcal{N}_{e+1}`$, which is empty before the seam. For an unused last action V supplies the names, as on the main page.
- In the list of assumptions, the one on encodings now has one name per action in the core, and the one on showing a name reads the seam bit for $p$.
- Tie, V1–V4 and a block proof's initial hash read these late bytes, and a second identifier covers them. The transparent pool's rules do not read them. Only the caches of Check and of Derive, which derives the challenges, may skip them.
- The minimum fee does not count $nf^1$. Relays accept a bundle with $p=1$ only together with $sy$, and S6.1(c) and S6.5 gain the condition that the opening of $yc$ is at hand.

**Lemma L4 (late nullifiers).** Assume Theorem M and the hypotheses of Theorem A, with correct circuits and (EQ) for the changed groups and items. On chains that follow these rules from block 0, with head items and full items, Theorem A holds with the same bound, $\varepsilon_0$ being that from Theorem M, and again without the sharper bound of Lemma S9.2. If the rules of Section 2 apply as well, add the hypotheses of Theorem L1, and read Theorem A as it is read there.

*Proof.* At the seam, the item and the witness both call $H$ with output $yc$, so the named words are the witness's $y^1$, and step (iv) stands. For step (iii), let a first spend insert its nullifier in epoch $f$, and let a second have index $e$ and height $h$, so that $f\le\mathrm{ep}(h)$. If $`f<e`$, step (i) applies. If $f=e$, the second spend shows that nullifier as $nf^0$. If $f=e+1$, it stands at the seam and shows it as $nf^1$.

Nor can one group proof be mined twice. The first time it inserted $nf^0$, which V tests in both epochs, or else $nf^1$, and $yc$ has only one opening. In Frz the game has $sy$, and any head that passes at the seam comes with its opening.

Under the rules of Section 2, select the lift proofs and run step (0) as in the proof of Theorem L1. That step reads only $d_1$, $ca$ and the window, which late nullifiers leave as they were. It puts real inputs under a true root, and V2′ gives $e\le\mathrm{ep}(h)\le e+p$, so the three cases above are still all there are. ∎

[We compute](../../code/sets/anchor-lifting/late_names_price.py) a saving of 8 or 9 bytes per payment in the second stage. In return, a relay that strips $sy$ makes the payment fail at the seam, and a wiped host cannot send it again. Under late nullifiers, pruning, restoring and paying once have only the sketch of Theorem L6. Cuts, liveness and Theorem B are open.

## 9. Moving the head checks into the lift proof

In the second stage, most of a large block proof's circuit is head items, at 11 hash calls per group. But a head item opens the same digest $d_1$ as a line does. So one zero-knowledge *head proof* can do both jobs, and go into the merge tree like a payment.

Three words of each head must stay in the block proof. Names have only 32 bytes, so a collision of names means something only if the reduction finds it quickly, and a head proof's witness is extracted slowly, by rewinding. If the named ports were known only from that witness, [our bound](../../code/sets/anchor-lifting/checks/head_bits_lagrange.py) would fall from 111 bits to about 57. So the block proof, which is read without rewinding, still hashes the three named ports of each group, 192 bytes, although it leaves their names to the head proof.

### The head proof

**Group.** Groups are as in Sections 2 and 8, except that there is no call af. Instead $ca$ is an ordinary port of each group. The first hash $`\hat{d}_1`$ covers its key, $nx$, the ports $y_0^0,y_1^0,yc,B,B',ca$ and the commitment $cr$ to the proof's columns, in four calls as before. Here $B'$ is the group's copy of the previous group's $B$, and these links carry the running balance around the ring. The digest $d_1$ keeps at least 62 bytes. V2′ bars $p=0$ at the seam, so the wallet hands over $sy$ and $y^1$ only if $p=1$.

**Head proof.** This is compiled, typed and seeded like the lift proof, with three grinding bits fewer than a group proof, in several sizes of up to 1,024 lines. A line now stands for one group. *Idle* lines, which hold V's constants, come first, and V checks that idle, live and dead lines fill the size exactly. The statement has the window, the table and the number of idle lines. For each line it has ty, $d_1$, $nx$, $g$, $C$, $nf^0$, $a_g$, the seam bit and $nf^1$, with V's names for an unused action. The circuit checks three things.

1. On each line, the head passes Open from position $g\bmod 8$, the ports $y_0^0,y_1^0,B$ have the stated names, and $ca$ commits to a root of the window as in Section 2. Lines at the seam need a separate type of head proof, which also opens $yc$ and checks its two names against $nf^1$.
2. Each ring closes. If $g>0$, then $B'$ is the previous line's $B$. The $B'$ at $g=0$ is carried forward, and must equal $B$ at $g=C-1$.
3. The *named words*, all the inputs of nm in list order, are passed to the block proof. If the head proof is a full item, they are its ports. If it is merged, they are hashed in a chain to one port, which a *word item* of the block proof opens in full. The word item is the head proof's own head item: unlike a lift proof, a merged head proof has a head, with this one port, and the item runs Open on it from position 0.

**Rule V6″** replaces V6′ and the second sentence of V6, and groups no longer have head items. It is checked bundle by bundle, at the bundle's own height $h$. The block declares which bundles are lifted and which lines are live, a line serving one group only. The anchor check's public bit and the block proof's initial hash are as in V6′.

- *Unlifted bundles.* Every content is a full item, and no line is live. Each octet shows $l\bmod 2^{15}$, with $`l\le h<l+\Lambda`$, and every item makes the anchor check on its own $ca$.
- *Lifted bundles.* V builds all fields of the bundle's $C$ lines, setting the seam bit exactly if $\mathrm{ep}(h)=e+1$. The lines are live and consecutive from $g=0$ in one live head proof. Each content lies in one live slot on a live path to a top item, or is one full item with the anchor check off.
- *Head proofs.* A live head proof counts as a content of size 8. It is a full item, or it lies in such a slot and has one word item on its statement and stub. It backs at least one content, and is tested at the height of each.
- *Windows.* The window must be *allowed*: $`hi\le h<lo+\Lambda`$; either $hi=h$, or $hi$ is a multiple of 16 above $h-64$; and $lo$ is the least that S6.4's rule on old anchors admits with $`hi+64<lo+\Lambda`$. So the choice of window carries at most 3 bits.
- *Dead lines.* The lines of a ring die together. Dead lines show their fields and are proved like live ones, but V never compares them with bundles. V10 allows 64 head proofs and 256 dead lines.
- *Long rings.* Only if $C>1024$ may a ring's lines be split, each $g$ once, into consecutive *pieces* in several live head proofs. A piece dies whole. Pieces are linked through *border names* in the statement, at most two per head proof: one for its first line that is not idle, and one for the word carried past its last line. Any other line with $g>0$ is linked to the line before it. So a piece that starts at $g>0$ must come first after the idle lines, where its first $B'$ is checked against the name $`a_{g-1}`$. One that ends below $C-1$ must come last, and if it started at 0, its carried word is checked against the name $`a_{C-1}`$. A dead piece shows its border names. The comparison at $g=C-1$ is made exactly if a line with $g=0$, not idle, stands at or before it.
- *Relayed bundles.* A merged bundle may travel with a head proof in which its lines are live, and with that proof's named words, which the receiver checks as an item would. Otherwise it travels with all its heads and slips, which the receiver checks outside the circuit: Open, Tie, $yc$ at the seam, and each $ca$ against V's $rt_l$ and the whole $l$, with every $l$ in one window allowed at $h$. Either way its contents are placed as for a lifted bundle.

Two natural simplifications of this rule would let an attacker create money in our design. Without af, the groups of an octet need not share $ca$. So making one anchor check per octet, as V6′ does, would let the other groups use made-up roots. And if a piece could stand anywhere, it could be linked to a dead line placed before it. That line could supply a false $B$ and break the ring's balance, as it does in [our toy model](../../code/sets/anchor-lifting/head_pieces.py).

### Safety and hiding

Theorem M gives a group the ports of its head item, and there are none now. We need it to return the group's own opening of $d_1$.

**Lemma L5 (extracting heads).** Theorem M holds with the same bound if its extractor also returns $\tau_1$ and the path to $d_1$ for each selected proof other than a merge proof. A group with no head takes the ports of its first extracted body.

*Proof.* Step 6 of M's proof recovers the bodies of these proofs, and a body that passes Check contains both values. The finder for collisions on 62 bytes already runs after the rewinding that yields these bodies (the Reads over contents, and the Fills), and the term $X_c$ already charges it $`1/W^{*}`$ and $`v/W^{*}`$. A second body of the same proof meets the first at $d_1$, which is step 7. ∎

Like a lift proof, a head proof is one statement, at position 0 of its stub, so its rounds are charged with $c'=1$ in place of 8. That pays for its three fewer grinding bits, as long as its round errors are at most those of S10.

**Theorem L6 (safety with head proofs; sketch).** Take the hypotheses of Theorem L1 and Lemmas L4 and L5 for these circuits, and let the proofs be complete. On chains that follow these rules from block 0, with $d_1$ of at least 62 bytes throughout, the following hold with the same bounds, the error $\varepsilon_0$ being that from Theorem M over all admitted types: Theorem A(a)–(d), read as in Theorem L1; Lemma 3; Proposition S6.2, with archives that keep $nf^1$; Proposition S6.7(a); Lemma L2, for an $a_g$ shown in a bundle; Lemma S7.3 and Theorem S7.4.

In Frz, the game's own bundle goes unlifted. The other bundles are placed as V6″ asks, and lifted ones come with their head proofs and word items, or with heads, slips and, at the seam, openings of $yc$, which pass the checks above in the window named for their lines. In the second case the game makes their head proofs itself, as full items. It goes window by window, and keeps the lines at the seam apart. In list order, a ring of at most 1,024 groups goes whole into the current head proof if there is room, and otherwise starts a new one. A longer ring fills the current one with its first piece, and each further piece starts a new one and fills it, as far as the ring goes. Each head proof takes the least size that holds its lines, with no dead lines. The guard of Frz is read on the block with these proofs, and skips V5 on them. The event Stop, an honest prover's failure, counts their nonces.

So the guard counts the game's head proofs against the caps of V10, beside those that came with the bundles. They are few. A height allows at most five windows, each with and without the seam, and within one of these ten classes any two consecutive proofs hold more than 1,024 lines. At the cap of $2^{13}$ groups there are at most seven disjoint such pairs, so the game makes at most $2\cdot 7+10=24$ proofs, of the 64 allowed.

*Proof sketch.* Select each head proof at its first stub, and use Lemma L5. A line's calls are part of the head proof's witness, and the group's calls are returned by Lemma L5. They lead from the same position to the same $d_1$, so they share $nx$ and the ports, barring a collision on 62 bytes among extracted values, which $\varepsilon_0$ pays for as in step (0). A word item has the head proof's port, by step 7 of M, so down the chain its words are those of the lines. A full item shows them as ports. Either way the reduction reads them from the block proof in time $T$. Let it call nm on them itself. These are clear calls, at most five per line and two per head proof, counted in $T$, and by the lines their outputs are the $nf$ and $a_g$ on chain. So Tie holds, and collisions of names are paid for among clear calls, as in Theorem A.

V built all the lines of a live ring, in order. So the $B'$ of group $g$ is the $B$ of group $g-1\bmod C$, by the circuit within a piece and by the border names between pieces, and step (ii) stands. Step (0) runs group by group, starting from the call ac. Lemma L4 runs with the line in place of the item, since another $nf^1$ under a known or repeated $d_1$ is a collision.

For Lemma L2, a shown $a_g$ has the planted $B_g$ as its word, and so as its port. An untouched group then gives a collision, and a touched one meets the calls of the host's try. Heads and slips checked outside the circuit give Tie and step (0) by clear calls. Tie gives each $B'$ the name of the previous group's $B$, so the words are equal unless names collide among clear calls. The lines then meet check 2, and with an allowed window the game gets a new head proof. Lemma 3, S6.2 and Frz then follow as in Theorem L1. The proof of S6.7(a) reads only txids and the transparent pool's rules, which have not changed. ∎

Using the round errors of S10, [our script](../../code/sets/anchor-lifting/head_bits.py) again arrives at 111 bits. Lemma Sz covers the largest head proof too, the seam type at 1,024 lines, which has 96,768 rows.

Theorem L3 holds by the same proof, given (Z1) for head proofs, which are simulated from their statements and named words. But the chain now shows more. A dead line publishes the nullifiers, descriptor and $nx$ of a dropped release, in 194 bytes (258 at the seam), and the block proof hashes its named words unmasked. A reader of the chain then sees conflicting spends and retries, and can use them to spot dummy inputs. An old head proof beside a new one also dates its bundles.

### The price

The head proof's [prototype](../../code/sets/anchor-lifting/head-proof) uses 74.5 rows per line and omits the seam type and long rings. A proof over 1,024 lines has 192 kB, and [takes](../../code/sets/anchor-lifting/times.out) 0.29 seconds to make, not counting grinding. Grinding adds about 0.15 seconds at a group proof's bits, and one eighth of that at three bits fewer. A 128-line proof is 105 kB. Working from the head proof's circuit, [we compute](../../code/sets/anchor-lifting/head_price.py) these changes to on-chain bytes for each payment:

| Payments per block | 910 | 75 | 16 |
|-|-|-|-|
| Second stage, without the lift | 902 | 1,230 | 2,380 |
| Head proof in a spare slot | −18 to −16 | −38 to −23 | −47 to +71 |
| Head proof under one more merge proof | −18 to −15 | −31 to −15 | −13 to +105 |
| Head proof as a full item | −13 to −12 | +22 | +231 to +282 |

Each range goes from an ideal layout to the prototype's. The ideal layout hashes only the named words of live lines and packs them fully. Every change includes nine saved bytes: eight in names kept off the chain by Section 8, and one from the shorter core. A spare slot exists only when the block prover would have built a merge that is not full anyway. A block with a single tree of 910 payments has three such slots, all below its top merge. A tree of exactly 16 has none, so that entry applies only to the sizes next to it.

From the prototype's times and those of Section 7, we estimate that the block prover's work in a full block drops from 3.1–3.3 core-seconds to 0.9–1.2. This assumes that a block proof's time depends only on its number of hash calls. The gains begin at about 300 payments per block, since a block proof over fewer heads takes under 0.7 seconds. For the miner this is a real saving, though a small one beside the [78 core-seconds](../../code/systems/logged-design/chain/run_times.out) spent on merging.

It comes with less freedom. A head proof, and so a block proof over it, is good for at most 64 blocks, against up to 4,096 before. A merged payment must be lifted, so small blocks cannot fall back on head items. And one bundle at the seam forces a second head proof, or the seam type, in up to 14% of blocks. That type makes four more calls per line, and with 20 more rows its circuit is 27% larger.

## 10. An idea: a token that anyone can lift

The slip is a secret, and that is why the lift makes only one hop. A payment could instead carry a public *token*, which anyone can move to a newer anchor. We describe one that uses only hashes, as an idea without proofs.

Suppose that only four anchors can be cited, with roots $rt^0,\ldots,rt^3$, and that the wallet uses $rt^1$ before the last two exist. It makes four Winternitz one-time signature keys, and commits to them under $d_1$. It signs $rt^0$ with key 0 and $rt^1$ with key 1, and passes on these signatures with the seed of keys 2 and 3. When $rt^2$ appears, anyone can sign it with key 2, hash the seed forward and forget the old one. In the end the token is four signatures on the four true roots, which an item of the block proof tests against V's own list.

Key 1 can sign only one message. A Winternitz signature reveals one link of each hash chain, at positions given by the message's digits. The wallet starts the chains of key 1 at the digits of its own root, checksum included, under a separate tag, so the earlier links do not exist. Its group proof shows that one of the keys was made in this way for the root that it used, without saying which. If that key has signed a true root, then the wallet's root was true. One more hash chain keeps the token from stopping short of the special key. It starts in the same way at that key's position, here 1, and the group proof shows this for the same hidden position. From outside the four signatures look alike, so after one private hop even relays should learn only that the anchor is no later than the one at which they first saw the token. A lifter still knows where it found the token, and a fork can show that the anchor lies below it.

The price is high. A 62-byte digest of a root has 248 digits in base 4, and the checksum has five. With links of 62 bytes, a signature takes $253\cdot 62$ bytes, or 15.7 kB. A circuit that tests it makes three calls per chain and 116 to hash the ends, as one message in blocks of 136 bytes. That is 875 in all. Eight anchors would take up to 125 kB and 7,000 calls, beside the 188 kB and 1,819 calls of a first-stage payment. If they stand eight blocks apart, they hide from the chain only as much as rounding anchors to a multiple of 64, and a payment that is days old still stands out. Whether such a token can be made small is open.

## 11. Prototypes and toy models

The [code folder](../../code/sets/anchor-lifting) has prototypes of the lift proof, in both stages, and of the head proof. They run on the group proof's own prover, with synthetic slips. [The prototype of the masked merge tree](../../code/zero-knowledge/masked-merge-tree/cap) builds the second stage's groups, heads and full items in the form of Section 2, with one more call in a head and two in a full item. The folder also has toy models of the validator's rules, with ideal proofs and small constants. Searches over pairs of spends, upgrades and malicious arrangements of lines find no double spend, false root or broken ring under V2′, V6′ and V6″. They do find them under weaker rules, for instance when a window is tested at the wrong height.

## 12. Related work

The idea of lifting an anchor is Tachyon's. Our lift is an instance of commit-and-prove, in which separate proofs are linked by a shared commitment, as in the LegoSNARK framework of [Campanelli, Fiore and Querol](https://eprint.iacr.org/2019/142). Its lines are zero-knowledge proofs of membership in a tree, which [Campanelli, Hall-Andersen and Kamp](https://eprint.iacr.org/2022/756) build from curves. [Benarroch et al.](https://eprint.iacr.org/2019/1255) give commit-and-prove systems for the statement of one line, that a committed value lies in a public set. [Campanelli et al.](https://eprint.iacr.org/2021/1672) prove membership for a batch in zero knowledge, with RSA accumulators.

The token is closest to the append-only signatures of [Kiltz, Mityagin, Panjwani and Raghavan](https://eprint.iacr.org/2005/124), which anyone can extend to a longer message. Its extra hash chain proves an inequality, as HashWires does ([Chalkias et al.](https://eprint.iacr.org/2021/297)). Its keys bind at one hidden position, like the commitments that [Goel, Green, Hall-Andersen and Kaptchuk](https://eprint.iacr.org/2021/422) use for disjunctions. It also resembles a ring signature whose ring grows after signing. [Aranha et al.](https://eprint.iacr.org/2021/1240) and [Avitabile, Botta and Fiore](https://eprint.iacr.org/2022/1568) study such extendable rings, and [Scafuro and Zhang](https://eprint.iacr.org/2021/1054) build one-time traceable ring signatures from hashes.
