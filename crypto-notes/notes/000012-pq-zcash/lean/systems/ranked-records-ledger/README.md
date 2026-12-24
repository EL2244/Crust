# The ranked compiler and its hidden counter

These files prove the deterministic core of Theorems 1 and 2 of [unlinkable merges at any depth from LWE](../../../notes/systems/ranked-records-ledger.md): a hop that meets the descent conditions passes evidence on, a valid object with a bad statement yields a base witness or a break, and the hidden counter supplies the ranks until it latches.

The primitives are ideal. Correct decryption, ciphertext lengths, completeness of both the trees and the arguments, and every error term are taken as hypotheses. An error term bounds events with respect to an arbitrary monotone, subadditive set function, with probability measures as one example (`SubP.ofMeasure`). Running time is not represented. Privacy, the ledger, and the fact that the LWE constructions satisfy these hypotheses are all proved on paper.

## What is proved

**The compiler** is in [DeterministicCore.lean](DeterministicCore.lean), under `RankedRecords.RankedCompiler`.

| Claim | Theorems |
|-|-|
| Wires that obey the table are a run of the claim circuit, and conversely (Lemma 7), for a table whose output wires compute the two parts (`Nand.OK`) | `Nand.sound0`, `Nand.sound1`, `Nand.sound2`, `Nand.complWire`, `Nand.run1` |
| The circuits of array $i$ read only the trapdoor and the secrets of lower keys | `Sys.trunc_congr` |
| The local step (Lemma 9) | `Sys.c_core` |
| A break, with a witness for its instance, gives a collision or a closure error | `Sys.c_break` |
| The same for the step circuit on ciphertexts, in which no secret occurs | `DeterministicCore.C_of_CC`, `DeterministicCore.cc_break` |
| An honest hop satisfies every instance, and a valid call returns a valid object (Theorem 1(a)) | `DeterministicCore.completeness_all`, `DeterministicCore.Alg.start_valid`, `DeterministicCore.Alg.step_valid` |
| The extractor ends with a base witness or a break (Theorem 1(d)) | `Sys.ext_ok`, `Sys.extract_or_break` |
| The union bounds of Theorem 1(c) and (d), with extraction from the batch argument assumed in place of Lemma 5 | `DeterministicCore.break_bound`, `DeterministicCore.extraction_bound` |

**The counter** is in [Odometer.lean](Odometer.lean), under `HiddenCounter`.

| Claim | Theorems |
|-|-|
| The wheel (Lemma 10) | `move_leaves_zero`, `move_raises_pot`, `moveOK_of_dvd` |
| One increment (Lemma 11(b) to (d)) | `Sys.odometer_facts` |
| A value survives any number of hops, unless the counter latches (Lemma 11(e)) | `Sys.payload`, `Sys.enc_val`, `Sys.payload_chain` |
| Rounding reads a value, or a preimage from a latch | `Sys.read_val`, `Sys.read_latch` |
| The ranks of an unlatched output meet (D2) and (D3) | `Sys.od_dRank`, `Sys.descent_closure` |
| Each key reads only earlier secrets | `Sys.key_St`, `Sys.key_body`, `Sys.key_holds`, `Sys.key_below`, `Sys.key_b`, `Sys.b_omits_la0`, `Sys.key_curold` |
| A chain latches within $2^L$ hops | `Sys.unlatched_bound` |

**The two together** are in [ExtendedSystem.lean](ExtendedSystem.lean), under `RankedRecords.CounterCompiler`. The counter adds no closure error (`same_eC`), and `ext_soundness_prob` is the union bound of Theorem 2(c). It assumes a bound on the probability that the counter holds a preimage of the one-way function (`Cur` or `Old`).

The rank conditions are formalized in [RankMaps.lean](RankMaps.lean), within `RankedRecords.RankDescent`. They force the set of ranks to increase like a binary number (`rise`). Hence a path of bad statements satisfying them is at most $2^L-2$ hops long (`Desc.path_len`). A public counter satisfies them at every step between depth 1 and depth $2^L-1$ (`hop_succ`) and attains this bound (`path_len_tight`).

Two definitions used in the statements recurse on a count of rounds, set to the page's own limits: the theorems run the extractor `ext` for $L$ rounds, and `out` runs `unroll` for the $i$ stages of array $i$. The extractor does not run out on an accepted bad statement with its array opened (`Sys.ext_ok`), nor does `unroll` on a witness for a merge with the true table and a bad blamed input (`Sys.out_stops`). Once either has returned, a larger count gives the same result (`Sys.ext_more`, `Sys.unroll_more`).

## Instances and counterexamples

For any ranked descent system, `DescentGeneric.wf` and `DescentGeneric.e1` satisfy the compiler's hypotheses within a model in which ciphertexts are symbolic, each of three wires holds a full word, a root is the whole array, and any tagged proof is accepted by the verifier. `NegativeCases` is an instance built from NAND gates and a trivial hash, in which an entry outside the table follows a rule that no entry of the table can have (`off_table`) and no cell fits rank 0 (`rank_zero`). `OdometerExamples` is a two-level counter. On toy systems with three ranks, [Instances.lean](Instances.lean) meets the hypotheses of the induction over stages (`claim_instance`) and of `Desc.path_len` (`counter3_path`).

The algorithms of Theorem 1(a) receive their tools as functions (`Alg`). They request the run of $`\mathsf{Cl}_1`$ only on a dummy or an accepted input, because finitely many bits cannot hold every list of roots (`no_run_on_all_roots`). `BitTools.alg` supplies such tools on 16 one-bit wires; there a root is one bit, valid objects have every pair of roots (`roots`) and the verifier accepts a tag.

Five hypotheses cannot be dropped. For four of them, a counterexample meets the theorem's other hypotheses and fails its conclusion: (D2) and (D3) in `Sys.c_core` (`ctl_leastRank`, `ctl_DRankAbove`), that the statement is bad in `Sys.ext_ok` (`ctl_bad`), and that the output is unlatched in `Sys.od_dRank` (`ctl_latched`). The fifth is that 32 divides $q$, in Lemma 10. The wheel's theorems assume `MoveOK`, the bound $`\lvert 32\,\mathsf{mv}-19q\rvert+32\beta\le q`$ on the move $\mathsf{mv}$, and the move $19q/32$ meets it if 32 divides $q$ and $`32\beta<q`$ (`moveOK_of_dvd`). At $q=33$ and $\beta=1$, where $`32\beta<q`$, no move meets `MoveOK`, and with either rounding of $19q/32$ as the move one half of Lemma 10 fails (`ctl_round`).

Small games fix the events behind the error terms. A break can arise with all of the error in extraction (`nonvac_forged_tag_world`) or in closure (`nonvac_closure_world`), and none of it in collisions. Where no proof is accepted or decoded, the terms for the outer proof, the switch and extraction are zero (`crypto_rejected`). In an example that meets (D1), the closure events are empty (`CounterNonvacuity.ordered`, `CounterNonvacuity.closed`).

## Names

| In Lean | On the page |
|-|-|
| slot `i`; plain cell | array $i$; tuple |
| `dg`, `rho`, `nu`, `ClBad` | $\gamma$, $\varrho$, $\nu$, $`\mathsf{Cl}_2`$ |
| types B, R, N | base, record, nest |
| `N_m` | the complaint tree of stage $m$ |
| odometer; payload | the hidden counter; its value |
| `sig`, `b`, `us`, `y_f`, `Lat` | $\omega$, $\mathsf{ctr}$, $`u^{*}`$, $\mathsf{im}$, latched |
| keys `r_j`, `X_j`, `t_j`, `t_mu` | $`\mathsf{a}_j`$, $`\mathsf{b}_j`$, $`\mathsf{t}_j`$, $\mathsf{v}$ |
