# Note 000009

The note's oracle algorithms are VCVio's programs without coins; for a single algorithm a uniform function is VCVio's random oracle. Since VCVio has no game for password-protected secret sharing, the note's games for it have no counterpart there. Its PRF game is set against VCVio's.

| In the note | Counterpart | Relation |
|---|---|---|
| `Alg`, `run`, `Queries`, `sub`, `play` without a stop | `OracleComp` over the oracle alone, evaluation, query bound, `simulateQ` | isomorphic, same results and counts ([Alg.lean](Alg.lean), [Full.lean](Full.lean)) |
| `Pr` | Mathlib's uniform `PMF` | equal |
| a uniform function on a finite domain | lazy random oracle | equal |
| full game, adversaries without coins | the note's challenger against any program | equal without coins; [below](#adversaries-with-coins) for programs with coins |
| `prfAdv` | the two experiments of `prfAdvantage` | equal, each averaged over the random oracle, which VCVio's game does not have; the distinguisher of VCVio has the oracle inside, so its calls to it are not counted |
| `hideAdv`, `bindAdv` | none proved | games relative to a random oracle, with contexts |

## Adversaries with coins

Every program with coins has a choice of its coins that does as well in the full game. A choice may depend on what the program has seen. Hence bounds on the advantage carry over, provided every choice, including those of chance 0, keeps the budgets and the assumed advantages. `right_key`, the bound on a client returning a false key, is not carried over.

## The two games of the note

The note has a full game and a restricted one. It proves that an adversary of the restricted game has the same advantage in the full one, for one-round protocols with public points, without typing errors (`advantage_full`). The table sets both, by reading, beside Section 2 of the paper, which follows Definition 1 of Jarecki, Kiayias and Krawczyk.

| Section 2 of the paper | Full game, [Game.lean](../../../000009-hash-based-ppss/lean/OneRound/Game.lean) | Restricted game, [Model.lean](../../../000009-hash-based-ppss/lean/OneRound/Model.lean) |
|---|---|---|
| password uniform in the dictionary, set-up | `play` | the same |
| static, active corruption; the adversary gets the values of those servers | `M`, `Adversary` | the same |
| it gets the key or a random key drawn once | `hide` | the same |
| it starts honest recoveries on sets of its choice and reads the requests to corrupt servers | `start`, `advance` | one, on a fixed set, or none |
| it delays or drops requests to honest servers and sees whether they are served | `deliver`, `refuse` | drops all |
| it writes the replies of corrupt servers and sees the key, the random key or ⊥ | `reply`, `advance` | never |
| it runs clients of its own | `request`, adaptively | one request to each honest server, all fixed first |
| servers keep state | `State`, `Session` | each server answers once |
| randomized adversary | no coins; see above | no coins |

The restricted game is for the lower bound, which a weaker adversary makes stronger. Its upper bounds (`tight`, `three_needed`, `hashed`) say nothing about the full game.
