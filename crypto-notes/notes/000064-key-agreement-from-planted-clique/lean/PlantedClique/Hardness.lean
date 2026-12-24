import PlantedClique.Hardness.HardPattern
import PlantedClique.Hardness.RareEvents

/-!
# Section 10. Two consequences of the assumption

The planted clique assumption contributes just two facts to the first proof.

1. **Rare events stay rare** (`rare_events`). If a small test accepts a weakly planted hypergraph with noticeable
   probability, wherever the sets are hidden, then it also accepts noise with noticeable probability. Otherwise we could
   run it on the link of each vertex, in a hypergraph of one order more, and so find a hidden set. By the companion
   note 000188, that is hard if finding cliques is.
2. **Some signed count is hard** (`some_pattern_is_hard`). A clique adds a little to the count of every pattern, and
   large patterns are so many that the mean of their counts would expose it. The first fact enters here too. With it, a
   test that is weakly correlated with a count on noise becomes an accurate counter on a graph with a clique.

| File | Content | Paper |
|-|-|-|
| `Vertices` | Finding a hidden set by testing each vertex. | |
| `Links` | A test for planted instances gives a test for each vertex. | Definition 10.3 |
| `RareEvents` | The first fact. | Lemma 10.4 |
| `Estimator` | From a correlation to an estimate, for both proofs. | Step 1 of Theorem 10.9 |
| `HardPattern` | The second fact. | Theorem 10.9 |

Of the rest of the section, Theorem 10.2 is in `Companion/Hypergraphs.lean`, Definition 10.5 and Lemma 10.6 are under
`Contiguity.lean`, and Lemma 10.7 is in `NearThreshold.lean`.
-/
