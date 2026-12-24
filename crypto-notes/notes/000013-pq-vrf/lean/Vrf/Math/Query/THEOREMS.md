# Theorems of this folder

Design or topic: Query trees: posteriors, redrawing and the learner of likely points.

Each row links the theorem and the definition that its claim names, if the theorem does not state the claim in place. A link shows the shortest end of the name that no other row of its table shares. The sentences cite theorems by their full names, which the file TOPS.txt of each table lists, and a namespace can differ from the path of its folder. The last column counts the lines of definitions that the statement reaches.

## Main results

| Theorem | Claim | What it says | Lines to read |
|-|-|-|-|
| [`posterior_again`](Posterior.lean#L261) |  | If the answers are a function of the world and the call, then given a program's result and log the world has the posterior distribution of the log, whatever the program. | 20 |
| [`again`](Posterior.lean#L85) |  | Bayes' rule: if the chance of a view depends on the world only through one event, the world may be drawn again given that event. | 11 |
| [`factors_loggedS`](Posterior.lean#L203) | [`Factors`](Posterior.lean#L78) | The log of a program that a deterministic host with a state answers has that form. | 19 |
| [`hit_le`](Posterior.lean#L329) |  | A program with q calls hits a hidden point with chance at most q epsilon, if each point is hidden with chance at most epsilon and the other answers do not depend on the hidden set. | 19 |
| [`exchange`](Redraw.lean#L108) |  | An oracle and its copy redrawn on a set that does not depend on its own answers are exchangeable. | 13 |
| [`blind_new`](Redraw.lean#L83) | [`Blind`](Redraw.lean#L32) | The j-th new point of a run does not depend on its own answer. | 17 |
| [`given_world_known`](Redraw.lean#L199) |  | Given an event that a party's table and a known table decide, the oracle is uniform outside both. | 26 |
| [`law_random`](Lazy.lean#L47) |  | A random oracle on finitely many points that is drawn as it is asked equals one drawn whole. | 34 |
| [`learner_calls_le`](Learner.lean#L101) |  | The learner of points that a party with K points holds with chance at least epsilon makes at most K/epsilon calls on average. | 38 |
| [`learner_done`](Learner.lean#L34) | [`Likely`](Learner.lean#L14) | After the learner no unasked point has chance epsilon or more. | 36 |
| [`hidden_hit_le`](Learner.lean#L139) |  | Let a party's table be fixed by its coins and by the oracle's values on the table. Given an event that this table and a known table decide, and under which no unknown point lies in the party's table with chance above epsilon, a program that sees the oracle alone asks such a point in q calls with chance at most q epsilon. | 43 |
| [`mean_le_cut`](More.lean#L80) |  | At fixed functions, a bound on the mean number of calls gives a bound on every path, at the price of Markov's inequality. | 22 |
| [`pins`](Witness.lean#L19) | [`Pins`](Witness.lean#L11) | Pins: logs hold the calls with their answers, a redrawn point takes the new answer, each point of a run is new at some call, and the cut changes only programs that pass their count. | 63 |
| [`hits`](Witness.lean#L39) | [`Hits`](Witness.lean#L35) | One call hits a uniform hidden point with chance 1/&#124;Z&#124;, which is the bound, and two calls hit it for certain if the answers show it. | 29 |
| [`blinds`](Witness.lean#L50) | [`Blinds`](Witness.lean#L45) | A blind set that moves with the oracle, and a set that is not blind and for which the exchange fails with 1/4 against 0. | 35 |
| [`hidden`](Witness.lean#L76) | [`Hidden`](Witness.lean#L68) | The premises on a party's table, a known table and an event hold together for an event of chance 1/4, and one call meets the bound 1/&#124;Z&#124;. | 69 |
| [`learns`](Witness.lean#L108) | [`Learns`](Witness.lean#L103) | The learner meets the bound K/epsilon when answers tell nothing, and one telling answer lifts a point's chance from 1/2 to 1. | 47 |
| [`needed`](Witness.lean#L129) | [`Needed`](Witness.lean#L125) | A draw that the world biases does not have the form of Bayes' rule, and one call meets the bound of the cut exactly. | 37 |
