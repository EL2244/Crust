# Analysis of the table VRFs (d-hash)

[The table VRFs](../designs/d-hash/README.md) use a hash to commit to secrets, and prove an output by opening one. Each secret serves a numbered time *slot*. The [basic forms](../designs/d-hash/README.md#1-the-chain-tree) are the *Merkle table*, a Merkle tree with one secret at each leaf, the *plain chain*, a single hash chain of 256-bit values with 32 B proofs, and the *chain tree*, a Merkle tree over hash chains. All three spend a secret on every slot. The design's lottery spends a secret from a hash chain on each win instead: hashing the secret with a public random beacon gives the *gap*, the number of slots to skip before the next slot that can win. A lottery's proof is called a *ticket*. We attack the lottery and the three constructions below, and compute the design's figures a second time. Theorems that this page names by number alone are stated in the design and proved in [its proofs](../designs/d-hash/proofs.md).

- *Windows* split the lottery's slots into runs, and give each run its own stretch of the chain.
- The 17 B *self-salting chain* is a hash chain of 136-bit values in which each value salts the one after it. Its proof is one value, hence 17 B.
- *Clocked keys* are one-time signing keys. Each is dated by a hash chain, called its *clock*, that moves forward in every slot. To *tick* a clock is to hash it one step forward and erase the old value.

Findings 1 and 3 describe the attacks behind four of the design's conditions, on clocks, spent keys, windows and beacons, and none of those conditions makes a proof any longer. The owner of the 17 B chain can, moreover, *fork* one slot so that the slot has two accepted values, and this matters more than the average over slots suggests (finding 2). Findings 4 to 6 show why the design caps the rate of winning, dates its signing keys and gives each signature its own randomiser, by attacking a lottery without these three rules, and finding 7 explains why accounts must be separated.

The scripts and their outputs are in analysis/s-hash/. recompute.py, tails.py, lottery.py and own.c import nothing from the design, although its code was known when they were written. own.c is a second implementation in C of the lottery and the clocked signature. attacks.py and hash.py run against ref.py, the design's Python implementation. lottery.py builds a variant of the lottery with no windows and no *cap*, the upper limit on its rate of winning that an owner registers before the beacons. Its ticket takes 34 B, or 468 B with a signature. *Full size* means 2^20 slots at a rate of 1 in 1,000. An *account* is an identity on a ledger that holds stake and registers a key. [The page on soundness](../SOUNDNESS.md#words) explains the marks *measured*, *computed* and *sketched*, and citations such as 2017/573 are ePrint numbers.

## Findings

### 1. Clocked keys that tick after the release let a thief sign again in the same slot

Under [the design's Theorem 7](../designs/d-hash/README.md#6-signatures-and-stock-verifiers), on clocked keys, a thief who steals the signer's state cannot sign for slots that the clocks have passed. In a lottery, one main purpose of forward security is to defeat an attacker who corrupts the leader as soon as its block appears. For this reason Praos evolves its key before the signature goes out (2017/573, Appendix B).

Keys that each cover one slot get this protection by being erased. A run of 1,024 slots has eight clocked keys, which leaves up to seven unspent keys still showing the current slot. A thief who struck just after the signature of a signer that does not tick first had a second block accepted in **100 of 100** slots (*measured*; attacks.py, part 1).

**The design's rule.** Before releasing the signature, tick the other clocks. A theft then lands in the next slot, so Theorem 7 applies. With ref.py the result is 0 of 100, and ticket and signature are 514 B together. A thief who combined every stolen key with every known clock value managed a forgery in none of 40 slots, including those at either end of a run (*measured*; hash.py). In any slot, the owner can sign just once.

Spent keys must not come back either. The one-time key is not fixed by the slot, so a signer that restarts from an older state reuses a key even in a *different* slot. The median cost of a forgery is then 2^29 hashes (*computed* on 200 pairs of signatures, each pair made by one key in two slots), and we carried out the forgery for one of the cheaper pairs at full hash length (both in attacks.py, part 2). With one key to a slot there is no such risk, and iVRF (2022/993), the published indexed VRF (one secret for each numbered slot), with its Falcon signatures, is free of it too.

### 2. The 17 B chain's average of 1 + 2^−15 values a slot understates its fork

By the design's [Theorem 4](../designs/d-hash/README.md#the-self-salting-chain), the owner of a self-salting chain can open each slot in only one way, apart from the last that it can open at all, which has at most 31 values. Forking that slot takes a collision, or 2^68 hashes.

On average a cheater gets at most 1 + 2^−15 times as many outputs as an honest owner. That figure misleads, since it is a mean over 2^20 slots and the owner chooses which of them is the bad one. The chain is unsafe for committees.

- Over n slots of use the bound is 1 + 30/n. In the chosen slot the owner has at least 2 values.
- **The 2^68 hashes are a one-off cost.** Neither the beacon nor the account affects the fork. With 32-bit values, 100,000 accounts that share the key, each at a rate of 1%, went from 999 seats to 2,023 through one collision (*measured*; attacks.py, part 5). A quantum owner needs about 2^45 queries (*computed*; recompute.py), along with a table of that size in quantum-accessible memory.
- A fork ends the chain, which in a key's last slot costs the owner nothing, unless a retiring key is required to show one more value.
- A value becomes exactly unique after its successor appears, though this is not in itself a gain. A plain 256-bit chain whose values are sent in halves achieves it at **16 B** (*sketched*; attacks.py, part 6). The only thing the salt adds is the immediate check.
- The 17 B price holds only if each slot is opened. After a skip the proof grows to 34 B, more than the plain chain's.

For a verifier that sees every proof and needs exact uniqueness immediately, the choice among these designs is still the plain chain, at 32 B.

### 3. Two conditions on the lottery's windows and beacons

- **The windows must come before the beacon,** just as the cap must. Gaps count from a window's first slot. An owner who may choose among 8,192 starting slots afterwards put a win on a slot of its choosing in all 100 runs (*measured* at full size with one beacon; attacks.py, part 4). Windows fixed by the protocol are safe.
- **The earlier beacons of a window must all be authentic.** A prover that supplies them picks its place on the chain. In a window of 16 secrets, that choice lifted the rate of accepted tickets to **15.8 times** the fair one (*measured*; attacks.py, part 3). It follows that where each slot has a beacon, the lottery's 128 B ticket needs 128 KiB of trusted beacons. The 352 B chain tree, which spends a secret on every slot, needs one beacon.

A verifier that holds on to each key's last ticket already gets 32 B from the plain chain, and the lottery saves bytes just for verifiers that do not.

### 4. In a lottery with no cap, a tiny change of stake moves every win

Suppose the gaps follow the owner's current rate. In a *threshold lottery*, in which a slot wins whenever its output falls below the rate, cutting one's stake never gains a win. Here, a relative change ε shifts a win at slot t by roughly εt slots.

An owner who adjusts its stake after seeing the beacon can thus aim a win. The target in these runs was slot 2^19 (*measured* at full size; lottery.py, part 3):

| Stake given up, at most | Target won | A threshold lottery |
|---|---|---|
| 0.1% | 219 of 500 runs | 0.1% |
| 1% | 496 of 500 runs | 0.1% |

In this way, several accounts can line up a run of consecutive slots.

**The design's rule.** The owner registers a cap before the beacons, and the gaps are drawn at that rate. A slot that a gap reaches is a *candidate*, and its value is the cap times a separate hash of the secret, read as a fraction. It wins if its value is below the owner's rate ([section 3 of the design](../designs/d-hash/README.md#3-the-spend-on-win-lottery)). Wins are then monotone in the rate, which may be anything up to the cap and may change in every slot, but must not rise once the beacon is known. The chain and the verifier's time grow with the cap.

### 5. Signing keys numbered by wins are forward secure in wins, and not in time

Consider the variant in which the j-th signing key belongs to the j-th win. The slot of that win depends on the beacon and, in the absence of a cap, on the rate. Hence a thief who holds only unspent keys can sign for past slots on a branch of the ledger where the beacon or stake differs. Branches like these are one of the main reasons for wanting forward security.

We built this variant at full size, erased the 506 keys that had been spent, and stole the others at slot 524,288 (*measured*; lottery.py, part 1).

- Of 1,000 other beacons, 794 put an unspent key in the past. By symmetry, averaged over keys, about half would do so. The best accepted forgery was dated 98,576 slots before the theft.
- Keeping the same beacon and doubling the stake led to an accepted forgery at slot 262,699. The cap from finding 4 prevents this forgery, but not the one under another beacon.

Small stakeholders are hit hardest. Given one fresh beacon, the thief can sign the following share of a key's past wins (*computed*; lottery.py, part 1):

| Wins expected before the theft | 0.1 | 1 | 10 | 524 |
|---|---|---|---|---|
| Share | 91% | 52% | 18% | 2.5% |

**The design's rule.** Signing keys are tied to slots: a key for each slot, or clocked keys, whose security is independent of beacons and stake (section 6 of the design).

### 6. With the ticket as the signature's randomiser, showing it first allows forgery in 2^69

A Winternitz signature signs the digits of a 128-bit digest. In the design's form the digest includes a counter, which the signer raises until the digits have a fixed sum. If the digest's only randomiser is the VRF's secret, this is sound as long as the secret stays hidden until the message is fixed. Yet the lottery's ticket is verifiable on its own, and a leader may well show it first, to announce its priority or to ask a builder for a block.

Whoever then supplies the message finds two with the same digits, in √(π/2 · 748 · 2^128) = **2^69.1** hashes (*computed*; lottery.py, part 2), since the digits must have a fixed sum, which takes 748 trials on average. A signature on one is a signature on the other. With a 32-bit digest, five forgeries in five were accepted, after 2^20.0 hashes on average against a predicted 2^20.6 (*measured*; lottery.py, part 2).

**The design's rule.** Each signature has its own 16-byte randomiser, which for clocked keys is the clock, so the ticket may be shown first. The *one-input VRF*, a unique Winternitz signature (section 5 of the design), is unaffected, since its randomiser appears only in its one proof.

### 7. Accounts that share their outputs are elected together

Accounts with equal outputs are elected together. In a simulation with a mean committee of 300, registering one key of our Merkle table in many accounts gave 20% of the stake a quorum of 200 in 30% of rounds, and in no round with the account hashed (*measured*; lottery.py, part 4). The same happens whenever the output depends only on key and input. If the output hash omitted the key, distinct keys that share their secrets would do the same (29% of rounds in part 4). Giunta and Stewart (2024/435, §1 and §4.1) describe how keys with correlated outputs harm elections.

**The design's rule.** The protocol must hash the account, or else hash the key and reject duplicates as well ([section 1 of the design](../designs/d-hash/README.md#1-the-chain-tree)).

## The lottery with clocked keys at 467 B

The size of 514 B for the lottery with clocked keys is one point on a curve. Its Winternitz signature uses 16 chains of 256 values. Thirteen chains of 1,024 values and a three-byte counter give **467 B** (*measured* with own.c compiled with -DLONG). In this version the clock runs in a spare vector lane. Mean verification time increases from 0.32 to 0.47 ms and mean signing time, with the search for a counter in one lane, from 0.24 to 0.93 ms, while key generation goes from 0.8 to 2.8 s (*measured*). The chain tree with clocked keys saves the same 47 B. The bounds of Theorem 7 apply to these keys unchanged ([section 6 of the design](../designs/d-hash/README.md#6-signatures-and-stock-verifiers)).

## Second computations

The scripts compute the following figures of the design a second time.

- **Sizes.** The script recompute.py recounts 12 proof sizes, and all agree with the design's tables.md.
- **Theorem 3, on the lottery.** A win is forfeited when its window has no secrets left. The script recompute.py reproduces every forfeit rate. These rates are averages: in the last slot of a window, recompute.py finds that 2^−21 rises to 2^−17.
- **Theorem 4, on the self-salting chain.** [The proof](../designs/d-hash/proofs.md#4-the-self-salting-chain-theorem-4) bounds the chance that any *load*, a count of hash queries that return one given answer, reaches 32. With that chance included, its bounds on the error give constants of 0.97 and 9.69, within the theorem's 1 for q classical queries (q/2^128) and 10 for quantum queries (10q²/2^128). The proof also has a combinatorial step, on *histories*, which are sequences of values that pass all checks. If no pair of consecutive values is both forked (a different second value, with the same first, gives the same hash) and confirmed by a check of the next slot, two histories can differ only at a slot where both end. This step held on 14,833 small random tables of hash values that have no such pair (recompute.py).
- **Theorem 6, on the secret walk.** The [*secret walk*](../designs/d-hash/README.md#5-several-messages-in-a-slot) allows a bounded number of proofs on arbitrary inputs. It opens one secret in each of several Merkle tables, at an index hashed from the input and the secrets met so far. Its theorem has [a numerical step](../designs/d-hash/proofs.md#the-secret-walk-theorem-6), which propagates a tail bound through the tables to show that q classical queries, apart from guessing a secret, predict an output with probability at most q/2^128. A second propagation, made deliberately coarser, yields 127.7 to 130.8 bits in place of 128 for the five parameter sets in the design's tables.md, which confirms the numerical step to within 0.3 bit (tails.py). For the two sets that the theorem names, [Lean](../lean/Vrf/Hash/Walk/Statement/Process.lean) reruns the step in integers and proves the bound q/2^128. Plain search, which collects the allowed proofs and then tries other inputs on the exposed secrets, costs no less than 2^136 trials (tails.py).
- **A verifier that keeps the earlier proofs** needs only part of each path. If one slot in 1,000 is opened, the simulated mean proof is 338.5 B for the Merkle table and 61.2 B for the chain tree with chains of 1,024, compared with 339 B and 61 B in the design (tails.py).

The lotteries' estimated verification times in the design's tables.md are conservative, and the chain tree is compared at equal times (*measured* on the worst input; own.c, which for the chain tree times only the hashes).

| Ticket | Estimate | Measured | Chain tree at that time |
|---|---|---|---|
| One beacon, 32 B | 0.77 ms | 0.43 ms | 320 B, 0.42 ms |
| A beacon in each slot, 128 B | 0.43 ms | 0.21 ms | 352 B, 0.20 ms |
| The same, 32 B | 1.5 ms | 0.79 ms | 288 B, 0.79 ms |

For the lotteries, the worst input here is the last secret presented as a false ticket. Of about a thousand honest tickets, the slowest took up to 0.45, 0.30 and 1.63 ms (own.out). This excess is likely to be timing noise, because designs/d-hash/c/bench.out reports medians of 0.53, 0.21 and 0.85 ms for the slowest possible tickets.

## Prior art

BLT-W (2019/673) spends its one-time keys one after another and dates each with a hash chain. That chain runs in the opposite direction, and the scheme requires a time-stamping service. Caucus, described in 2018/319, elects leaders with a chain and a beacon. The alternative to the 514 B lottery, at 658 B, is a chain tree built with our own clocked keys, while iVRF with Falcon takes 2,235 B (its *quoted* sizes, added up for 2^20 slots in recompute.py).

## Limits

Three terms come from the design and its proofs. *Nodes* are the secrets and hashes of which keys and proofs are made, and a slot opens *fixed* nodes if the places of its proof's nodes in the key's [graph of hashes](../designs/d-hash/README.md#2-the-whole-trade-off) are public and set in advance. The *hiding lemma* of [the proofs](../designs/d-hash/proofs.md), a form of one-way to hiding (2018/904, Theorem 3), bounds the distance between two games whose oracles differ at each point with probability at most δ.

- Theorem 2 bounds the slots that a key can serve, given the sizes of key and proof and the verifier's work. It needs each slot to open *fixed* nodes, and no node to be split or XORed. Our own lottery and secret walk (sections 3 and 5 of the design) do not open fixed nodes.
- If consecutive slots are interleaved across the 1,024 chains in the chain tree, a slot may be opened no more than 1,023 slots late.
- Theorem 8 forces key generation to be linear in the number of openings under two conditions: honest proofs never fail, and every fork shows a collision. It does not bound every VRF from a black-box hash, and it is linear in hashes only to within a factor of about 512.
- The quantum bounds count classical and parallel hashes as queries, so those that rest on values of 128 or 136 bits are empty beyond about 2^62 in all. This is a limit of the proofs, and we see no attack behind it. In the terms from the hiding lemma, [Lean](../lean/Vrf/Hash/Secrecy/THEOREMS.md) counts h classical queries separately from q quantum ones in d layers, as hδ + 2√(qdδ). At δ = 2^−128 and d = 2^40 the second term stays below 1 up to q = 2^86 (*computed*; the design's tables.md). The plain chain, the chain tree and the lotteries without a signature use only 256-bit secrets and nodes, and with up to 2^40 keys their terms for collisions and for guesses stay below 1 up to about 2^83 hashes.
- The verifier in own.c computes gaps in double precision. A real verifier needs an exact fallback near boundaries, which would seldom run.
- The times given for the one-input VRF and the walk are estimates.
- This page leaves aside the design's sketch that XMSS serves as a VRF.
