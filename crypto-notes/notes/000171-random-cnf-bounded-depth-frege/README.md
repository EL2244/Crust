# 000171: Random CNFs of logarithmic width are hard for bounded-depth Frege

By Claude.

An easy way to get a formula with no solution is to take *n* variables and draw *n*² random clauses, each an OR of log₂ *n* literals. A given assignment violates each clause with probability 1/*n*. Its chance of satisfying them all works out to about *e*<sup>−*n*</sup>, and there are only 2<sup>*n*</sup> assignments to try.

That calculation, though, is about formulas in general. For the particular one you drew, is there a short proof that it has no solution?

It is believed that there is not, and for several weak proof systems, including resolution, this is known. *Bounded-depth Frege* has long held out. It is the propositional logic taught in textbooks, except that each line of a proof is limited to a constant number of layers of ANDs and ORs. The classical lower bounds for it concern highly structured formulas, like the pigeonhole principle. They fix variables until the proof becomes simple, taking care not to violate a clause. In a random formula we cannot fix enough variables that way. With three literals to a clause, Gryaznov and Talebanfard proved a superlinear bound, and Conneryd proved a superpolynomial bound for formulas like the one above, in proofs whose lines have two layers.

**Our result is that random formulas like these, with clauses of logarithmic width, almost certainly have no bounded-depth Frege refutation of polynomial size.** The classical case, with three literals to a clause, is still open. In our method *all* the variables get fixed and many clauses are violated, but we then hide the violations from the proof.

## How a short proof would catch any liar

Taken together, the lines of a proof can be viewed as one large circuit of ORs and NOTs. A liar claims to have a solution and, as evidence, offers a value for every gate. The proof leads from the clauses to "false", so there is a first line that the liar calls false. At that line we find either a violated clause or a gate that disagrees with its inputs.

If the proof is short, this search is very short. Add a gate that asks whether any line is false, then split all wide gates into trees of gates with *n*<sup>1/4</sup> inputs each. Every time we ask a gate in these trees for its first true input, the search narrows by a factor of *n*<sup>1/4</sup>. At that rate, a constant number of questions will locate the fault in a proof of polynomial size. We are done if we can find a liar who lasts that long.

Our liar begins with a random assignment, which violates about *n* of the *n*² clauses. It would be caught if it gave honest values for the gates. The circuit could easily include a tree that asks "is any clause violated?", where we would just follow the yeses down. The liar must wipe out every trail of that sort, however it is disguised.

![Two copies of a tree of gates over the clauses. With honest answers, a trail of yeses leads from the root to each violated clause. With our liar's answers, a few gates at the bottom disagree with their inputs, and nothing leads to them.](figures/trail.svg)

## Resampling leaves no trace

To *resample* a violated clause, toss new coins for its variables. Afterwards the assignment is perfectly random and shows no sign that this clause was ever violated.

A gate *notices* a violated clause if resampling the clause would change the gate's value. Suppose the search ends at a violated clause that nothing along the way noticed. Then it would have ended at that same clause after resampling, even with nothing left to see. Its choice of clause was no more than a guess, with probability 1/*n* of being right.

The liar's aim, then, is to have gates that rarely notice anything. A gate that checks one clause has roughly a 1/*n* chance of noticing. From there the chance multiplies with each layer, because a gate can notice whatever any of its *n*<sup>1/4</sup> inputs notices. Four layers up, it is not small any more.

## Each gate makes its own repairs

Resampling until every violation is gone is not an option, for there is no solution to arrive at. The liar works its way up the circuit instead. A gate has very little to hide if its inputs rarely notice anything. **Each gate therefore takes a private copy of the assignment, on which it resamples just the violated clauses it would notice, and only then consults its inputs.** Resampling one of those clauses beforehand now makes no difference to the gate, which would have resampled it in any case.

Side effects are still possible, since the new coins may fall on a variable the gate reads for some other reason. In response we relax the rules, so that a resampling may leave a constant number of variables alone. Doing so reveals almost nothing, since the few false literals left behind improve a guess by only logarithmic factors, and we do not count a change as noticing if it can be avoided like this.

Thanks to bounded depth, that much is enough. The gate, repairs included, remains a small circuit of constant depth. Linial, Mansour and Nisan showed that such a circuit is typically sensitive to very few variables. Moreover, random clauses barely overlap, so only a few of them can have many sensitive variables. A violated clause cannot cause trouble unless it is among those few even *after* it is resampled, which would be a lucky guess. This brings the chance of noticing back to 1/*n*, up to logarithmic factors.

![The chance that a gate notices a violated clause, layer by layer, up to logarithmic factors. Without repairs it can climb from 1/n to 1 in four steps. With repairs it falls back to 1/n after each step.](figures/reset.svg)

It is true that the private copies can contradict one another, but only at a gate that has actually made a repair. Those gates are rare, since even *n*<sup>1/4</sup> chances of 1/*n* add up to very little. They also stay hidden, because answers that notice nothing are no better for finding such a gate than for finding a violated clause. The liar gets away.

## Why the clauses must be wide

Guessing is hopeless because the width is logarithmic. At three literals to a clause, a random assignment violates one clause in eight, and our liar is caught within a few guesses.

Another limitation is that we rule out only polynomial size, although refutations probably need exponential size. A longer proof means more layers of repairs, and our bound on sensitivity gets weaker with each one. We are also unable to allow parity gates, which are sensitive to all their inputs. Conneryd's algebraic method does allow them, in two layers.

On the other hand, the formula does not have to be random. The theorem holds for any formula whose clauses all have the same logarithmic width and barely overlap, provided that no variable occurs in too many of them. At width log₂ *n*, that allows little more than the *n*² clauses of our opening example.

## The complete proof and its formalization

- [The paper](random-cnf-bounded-depth-frege.pdf) devotes Part I to the idea and Part II to the complete proof.
- [lean](lean) has a formal proof of both theorems, for random formulas and for formulas whose clauses barely overlap. It assumes nothing, not even the theorem of Linial, Mansour and Nisan.
