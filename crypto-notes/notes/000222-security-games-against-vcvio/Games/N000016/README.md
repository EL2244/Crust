# Note 000016

The note's programs are VCVio's programs over an oracle and a second oracle that draws from a named law, and its random oracle is VCVio's. Since VCVio has no game for indifferentiability, the two worlds are written as implementations of an oracle with two interfaces over its random oracle ([N000016.lean](../VCVio/N000016.lean)). A security game's world is written the same way ([N000016Games.lean](../VCVio/N000016Games.lean)). VCVio's experiments run programs with fair dice; the rows marked * are for distinguishers, simulators, games and adversaries of this kind.

| In the note | Counterpart | Relation |
|---|---|---|
| `Prog`, `run`, `bind`, `via`, `rename` | programs of note 000005, `OracleComp`, `simulateQ` | isomorphic, same laws ([Prog.lean](Prog.lean), [Composition.lean](Composition.lean)) |
| `Asks`, `Cost` | `IsQueryBound` with free dice | equal * |
| `randomOracle` | `randomOracle` | same answer and same table, from every table |
| `accept`, `win` | probability of the output true | equal * |
| `realWorld`, `idealWorld` | one program in the random oracle model | equal; for finitely many messages, a uniform function drawn at the start |
| `advantage` | `boolDistAdvantage` of the two experiments | equal * |
| `Indifferentiable` | the bound for all distinguishers with fair dice | equivalent for a simulator with fair dice, since other coins do not help a distinguisher |
| `samplerSim` | query, uniform coins and sampler behind `withCaching` | no oracle tells them apart; at most one query for a query |
| `jointDist` | `etvDist` | equal |
| `compose`, `against` | `simulateQ` of the adversary under the simulator, and of the game under the adversary | equal * |
| the composition theorem and its count of queries | the same statements on VCVio's experiments | proved from the note's * |
| `beside` | `parallelStateT` | equal |
| `tries`, `tryOracle`, `meanTries`, `sharedWorld`, `targetGame`, `Respects` | none | |

[N000016Maps.lean](../VCVio/N000016Maps.lean) states the bounds for DERIVE, the note's map from bytes to points, on P-384 and P-521 against all of VCVio's distinguishers, and `bounds_iff` carries over any other bound for the simulator of a sampler. Curves, maps, samplers, the types of answers and the weights of queries are those of the note on both sides.
