import PlantedClique.Security.RealRuns
import PlantedClique.Security.NullRuns

/-!
# Section 11. Security of one run

There are two results. What is small on null runs is small on real ones (`real_runs`), and if the pattern is hard, then
a null run hides Bob's sign (`null_runs`).

The first is about Alice's signal and the second about Bob's, and their proofs begin alike. A party uses its signal φ
only in its first message, through a *spike* ρ c φᵀ along a secret vector `c`. The later messages tell Eve something
about `c`, but they leave it *tame*: a reduction can still make it from the hidden sets of a planted hypergraph, without
knowing these sets. So an efficient test that is small on noise and large on spikes would find hidden sets. If planted
cliques are hard to find, there is no such test, and we say that spikes are *faint*.

| Files | Paper | Step |
|-|-|-|
| `Definitions`, `Transcripts` | | The two properties, and the part of a run that they concern. |
| `Readouts`, `Tame`, `TameVectors` | Definition 11.1 | Noise, signals and their tensor products are tame. |
| `Reduction`, `Contiguity`, `Spikes` | Lemmas 11.5, 11.6 | Spikes are faint. |
| `Given`, `NearlyTame`, `Posterior` | Lemma 11.2 | The rounds leave a party's first vector tame. |
| `Simulators` | Corollary 11.3 | So a small circuit can write the transcript from a spike. |
| `RealRuns` | Proposition 11.7 | Alice's spike is all that sets a real run apart from a null run. |
| `BobsReply`, `LinearForms`, `NullRuns` | Proposition 11.8 | Of Bob's spike, the filter leaves only a signed count. |

The files can be read in this order, and the heart of the matter is `NullRuns`. Most of the arithmetic is in `Sizes`. In
the statements, `∀ᶠ L in large, L.v = v → …` reads "for patterns on the nodes 0, ..., v and all large `n`".

The proofs of the two propositions have the paper's steps. Their common beginning differs in two ways. Tame laws, which
come with a few rules, replace the paper's dominated distributions. And Lemma 11.6 is deduced from contiguity, without
the paper's calculation.
-/
