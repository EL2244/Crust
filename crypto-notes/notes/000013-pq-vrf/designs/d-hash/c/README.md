# C prototype at 2^20 slots

The prototype implements the Merkle table, the chain tree and the spend-on-win lottery of [the design](../README.md). Each commits to secrets that serve 2^20 numbered *slots*, and proves an output by opening one secret. The Merkle table has one secret at each leaf of a Merkle tree. The chain tree is a Merkle tree over 1,024 hash chains of 1,024 secrets each. The lottery keeps a secret until it wins, rather than spending one on each slot. Run `make test`, `make taint` (which requires clang and Valgrind) and `make bench`; all three build into build/. test.out holds the output of the first two, and bench.out that of `make bench`. Keys and messages are drawn from a seeded stream.

The lottery ([section 3 of the design](../README.md#3-the-spend-on-win-lottery)) cuts the slots into *windows*, and gives each window its own stretch of secrets on one hash chain. A *beacon* is a public random string, and an *epoch* is a run of slots in one window that share a beacon. A *draw* is the output of a secret on the owner's account, the epoch and the beacon, read as a fraction. Before the beacons, the owner registers a *cap* on its rate of winning, here 1 in 1,000. Its *schedule* then runs through each window, one secret after another. A first draw gives the *gap*, the number of slots to skip, and the slot reached is a *candidate* if it lies within the epoch. The schedule then goes on from the next slot with the next secret. If the gap leaves the epoch, the same secret draws again in the window's next epoch. A candidate's value is the cap times a second draw, and it *wins* if that value is below the owner's rate.

Times in the table are median milliseconds, *measured* on one Cascade Lake core with SHA-256, AVX-512 and gcc 13.3. Figures in brackets are the estimates of [the design's tables](../tables.md), which add up the unit costs of the operations and [multiply the sum by 2](../../../model/timings.md#how-to-estimate-a-running-time) as a margin. A *cached* prover keeps part of its key expanded: the top ten levels of the Merkle table, or the tree and the current chain of the other designs. A prover *from seed* generates the key again first, and in a lottery it then runs the schedule of one window up to the key's last win. The column *Verify* is for a random slot or win. The slowest verification is at the last step of a chain in the chain tree, and in a lottery for the last secret of the last window, spent near that window's end. The estimates of verification are for this slowest case.

In the first lottery row a single beacon serves all slots, and the cached time is the mean for finding a win and proving it. The last two rows are lotteries with a new beacon in each slot, on one chain and on eight chains under a Merkle tree, and their cached time is for the winning slot alone.

| Design | Proof, key (B) | Key generation | Prove, cached | Prove from seed | Verify | Slowest verification |
|---|---|---|---|---|---|---|
| Merkle table | 656, 48 | 89 (150) | 0.084 (0.15) | 90 | 0.0096 | 0.0096 (0.015) |
| Chain tree | 352, 32 | 19 (38) | 0.00048 (0.001) | 19 | 0.11 | 0.20 (0.36) |
| Lottery, one beacon | 32, 32 | 0.29 (0.51) | 0.0016 (0.0021) | 2.0 | 0.19 | 0.53 (0.77) |
| Per-slot beacons, one chain | 32, 32 | 0.60 (1.1) | 0.00093 (0.001) | 2.4 | 0.44 | 0.85 (1.5) |
| Per-slot beacons, eight chains | 128, 32 | 0.25 (0.3) | 0.00095 (0.001) | 1.5 | 0.11 | 0.21 (0.43) |

When a slot lies on a chain other than the cached one, the prover of the chain tree first recomputes that chain, and the proof takes 0.20 ms. Key generation for the Merkle table and the chain tree takes about three times as long when only AVX2 is used (the build with `-march=haswell` in [bench.out](bench.out)).

**Tests.** Honest proofs verify, and verification fails when any bit of a sampled proof, key or slot is flipped. The design's Python implementation, [ref.py](../ref.py), encodes its hash inputs in other bytes. After [crosscheck.py](crosscheck.py) has re-encoded them, ref.py reproduces seven keys at the full size of 2^20 slots, and about 5,000 proofs ([test.out](test.out)).

**Left by the design to an implementation.**

- The algorithm for the gap. In the lottery with one beacon, the slowest verification with plain 256-bit arithmetic takes **1.5 ms, twice the estimate** (the build with `-DNO_SHORTCUT` in bench.out). We use 64-bit arithmetic with an exact fallback.
- The encodings. They must include the message's length to be prefix-free; otherwise SHA-256's length extension would make outputs predictable. With a beacon in each slot, the hash input of a draw must be padded if each further beacon is to cost one compression of SHA-256.
- How to derive the second draw, which gives a candidate's value, and how to assign windows to chains.
- Since the key does not bind the layout, that is, the map from slots to places on the chains, the protocol must fix it.

**Constant time.** Valgrind, on gcc's build for AVX2, found no secret-dependent branch or address in key generation, the proofs of the Merkle table and the chain tree, the lottery's draws, the prover's computation of the gap (`gap_exact` in [lottery.h](lottery.h)) or its test for a win, and it reports four planted branches. MemorySanitizer found none on clang's build for AVX-512, but it misses the two planted branches that a secret reaches only through carries, so it says nothing of the gap and the test for a win ([blind spots](../../../code/taint/README.md)). The lottery's schedule does branch on whether each gap ends within its epoch, so timing can reveal how many candidates an epoch holds, and whether its last slot is one. It also divides the slot after a candidate by the length of an epoch, and neither checker runs it. At a rate equal to the cap, every candidate wins. Verifiers do not run in constant time.

**Not implemented:** the wiping of secrets, forward security and the authentication of beacons. The verifier is not told how many beacons it has, so its caller must refuse proofs of wins in future slots.
