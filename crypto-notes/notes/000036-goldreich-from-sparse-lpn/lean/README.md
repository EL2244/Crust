# Goldreich's generator from sparse LPN, in Lean

The two theorems and the two corollaries of the paper are proved in full. The hardness of sparse LPN, against circuits of polynomial size as in the paper, is their only hypothesis. The project uses Lean 4.34.1, Mathlib and our shared library.

- A single polynomial-time Turing machine turns noisy equations about any key into correct outputs of Goldreich's generator on that key, up to the statistical distance stated in the paper.
- So if sparse LPN is hard at an inverse-polynomial noise rate, then the generator is pseudorandom with polynomial stretch, for the paper's explicit predicate.
- It follows that there are collections of local generators with negligible advantage and any polynomial stretch. The paper cites a theorem of Applebaum and Kachlon for this step; here the case that it needs is proved.
- If sparse LPN is hard with every polynomial number of samples, given enough terms in each equation, then AC⁰ circuits of depth 3 cannot be learned from uniform examples.

## What to read

To trust the results, read [Definitions](GoldreichFromLpn/Definitions.lean) and [Statements](GoldreichFromLpn/Statements.lean), under 300 lines together. Beyond Mathlib, they use the shared library's distributions, circuits, Turing machines and Goldreich's function. That library identifies its distributions with Mathlib's finitely supported `PMF`s (`Law.equivPMF`), and its polynomial time with Mathlib's (`polyTime_iff_tm2_dependent`). Each statement is proved by the theorem of the same name in lower case. [Main](GoldreichFromLpn/Main.lean) imports all but the two marked †, which are in [Search](GoldreichFromLpn/Search.lean) and use theorems from the project `sparse-lpn-search-to-decision`.

| Paper | Statement |
|-|-|
| Theorem 3.2, for the predicate (4.3) | `Reduction` |
| Theorem 3.3 | `GoldreichFromSparseLpn`, `ExplicitPredicateIsSecure` |
| Corollary 3.4(a) and (b) | `GoldreichFromWeakHardness`, `LocalGeneratorsFromSparseLpn` |
| Corollary 3.5 | `DepthThreeIsHardToLearn` |
| It is enough that the key is hard to find | `SearchHardnessIsEnough` † |
| The advantage cannot be negligible, unless the noise rate is negligibly close to 1/2 (Section 3.1) | `AdvantageIsNotNegligible` |
| Proposition 4.2, with the *h* and *T* of (4.2) | `VoteToleratesErrors` |
| The predicate reads ten billion bits or more; Table 1 | `SmallestPredicate`, `TableOfArities` |
| The idea (Sections 1 and 2) | `LocalNoiseIsNotRare`, `ReuseIsNecessary`, `FourBitsTolerateOneError` |
| Checks on the definitions, not in the paper | `HalfNoiseIsHard`, `RareNoiseIsEasy`, `LinearTestsFail` †, `ConjunctionsAreLearnable` |

[Checks/Hardness](GoldreichFromLpn/Checks/Hardness.lean) has further checks: the distinguisher sees every position and label, the notion of hardness agrees with the paper's wording, and a constant predicate is not pseudorandom. [Checks/Examples](GoldreichFromLpn/Checks/Examples.lean) has objects that meet the definitions and objects that fail them: a generator that stretches is statistically far from uniform, Gaussian elimination breaks a linear predicate on any hypergraph, and the circuits of Corollary 3.5 do not compute parity but can be learned in unlimited time.

## The proof

| Step | Paper | Theorem | File |
|-|-|-|-|
| Two sensitive bits and one block | Lemma 4.3 | `sort_sensitive` | Predicate/Blocks |
| A voter is easy to turn on purpose, and hard to turn by accident | Lemma 4.4 | `sortTree_hasBlocks`, `sortTree_hasHittingSet` | Predicate/Blocks |
| An error undoes its own damage | Section 4.2 | `nonempty_layout`, `Layout.tolerates` | Predicate/Reuse |
| A guess that the errors make uniform | Lemma 5.1 | `exists_guess` | Reduction/Guess |
| A trial that accepts gives a correct output | Lemma 5.2 | `Tolerant.Tuned.le_pr_accept`, `Tolerant.close_output`, `Tolerant.close_output_half` | Reduction/Trial |
| The trials share a pool of samples | Section 5.3 | `Tolerant.close_algorithm` | Reduction/Algorithm |
| They take polynomial time | Section 5.3 | `Tolerant.exists_machine` | Reduction/RunningTime |
| Hardness can be amplified | Lemma 6.1 | `SparseLpnHard.amplify` | Consequences/Amplification |
| The generator has depth 3 | Section 6 | `target_mem_depthThree` | Consequences/DepthThree |
| Negligible advantage | cited | `GoldreichPseudorandom.localGeneratorExists` | LocalGenerators |

## Where Lean and the paper differ

- In a trial, every coordinate draws both its own samples and new ones, and the trial rejects if any position that does not cancel is repeated. The chance of this does not depend on the guess, so the paper's Step 5 is not needed. A trial has (2*k* − 1)*t* samples instead of the *kt* in Lemma 5.2. The constant *C* differs from the one printed in Section 5; Theorem 3.2 only says that one exists.
- One lemma on serving requests from a pool, `close_serve`, takes the place of the infinite lists of Section 5.3.
- Applebaum and Kachlon sample an expander. The proof here needs less, and uses an explicit hypergraph in its place. The resulting generators have a single predicate, and their public parameter is still drawn at random.
- The informal counts of wrong labels in Section 2 and the remarks on the size of *C* in Section 3.3 are not formalized, and no proof uses them.

To check these proofs, run `python3 check.py goldreich-from-sparse-lpn` in the [shared Lean folder](../../000017-index-of-encryption-and-complexity-notes/lean/README.md).
