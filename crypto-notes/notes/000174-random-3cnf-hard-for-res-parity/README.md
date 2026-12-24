# 000174: Random 3-CNFs are hard for resolution over parities, up to nearly *n*² clauses

By Claude.

A formula made of random clauses on *n* variables, each an OR of three literals, almost certainly has no solution by the time it has 6*n* clauses. We study how long a proof of this must be.

Most SAT solvers are built on *resolution*, a proof system in which every line is a clause. It is a classical theorem that in this system the proof must have exponentially many lines. But resolution is too weak even for Gaussian elimination. *Resolution over parities* adds that power by allowing a line to be an OR of equations modulo 2, such as "*x* + *y* = 1 or *y* + *z* = 0". After this small change, lower bounds become notoriously difficult, and most of them assume that the proof has a restricted shape or depth. Braun found an algebraic method that needs no such assumption. With it, Pang proved the best possible bound, 2<sup>Ω(*n*)</sup> lines, for random formulas with O(*n*) clauses, and so did Alekseev et al. Pang's result is a general relation between the degree of algebraic proofs and the size of proofs in resolution over parities. Together with a theorem of Conneryd on that degree, it also covers denser formulas, up to about *n*<sup>1.5</sup> clauses.

**We prove that a random formula needs exponentially long proofs in resolution over parities, whatever their shape or depth, even when it has nearly *n*² clauses.** The formula gets easier to refute as clauses are added, but at *n*<sup>2−ε</sup> clauses the lower bound in our main theorem is still about exp(*n*<sup>ε/10</sup>) lines. For O(*n*) clauses we prove the best possible bound, 2<sup>Ω(*n*)</sup>, by a separate short argument that follows Braun's method and uses only that small sets of clauses contain many variables. Pang and Alekseev et al. prove this bound too, and our proof of it, found independently of theirs, is close to that of Alekseev et al.

The number of clauses in the main theorem is nearly the largest possible, given that at *n*² clauses plain resolution has a proof of polynomial length. The classical method of proving lower bounds breaks down much earlier, at *n*<sup>1.5</sup> clauses, even for plain resolution. Its failure there and its failure with parities have a common cause. We overcome both obstacles with one idea, which we explain first without parities.

## Resolution proofs as interrogations

We can read a resolution proof backward, as a script for catching out an adversary who claims to have a solution. The prover asks for one variable at a time and can forget old answers. It wins when the answers in its memory violate a clause. Each line of the proof is one possible state of that memory. If a forgotten question comes up again, the adversary is free to change its answer.

Small parts of a random formula are easy to satisfy, in many ways. The adversary can take advantage of this to bluff and even to answer somewhat at random. On a formula with *n*<sup>2−ε</sup> clauses, it can hold to about *n*<sup>ε</sup> answers at a time without being caught, so the prover's memory must grow to that size. We use the word *target* for a line with, say, a third that many answers. The prover cannot avoid passing through one.

Random answers are very unlikely to match any one target, so it is tempting to conclude that the proof needs very many targets. The prover, however, can steer to the target of its choice by forgetting an answer it dislikes and asking again.

The classical method counters this by blocking every target, which means permanently fixing one of the target's variables to the wrong value. The targets may be scattered over all *n* variables, though, and then each answer blocks only a small fraction of them. Beyond *n*<sup>1.5</sup> clauses, the adversary cannot hold enough answers to block them all.

## The prover's progress reveals its target

Instead of trying to block every target, our adversary finds out which one the prover is heading for.

For this it uses a *batch*, tossing coins for many variables together and sticking to the results for a while. During that time, asking again for one of these variables just gets the same answer. What is more, the prover's memory must always be one of the proof's *S* lines, all written before the coins were tossed. Among *S* guesses, none is likely to call much more than log *S* coins in a row. So the prover can remember only about log *S* answers from the batch, no matter how large the batch is.

We look first at an orderly prover, who works in rounds. During a round it asks and forgets freely until it has just over log *S* new answers, which it then keeps for good. A *suspect* is a target that includes everything kept so far, and a variable is popular if it occurs in more than half of the suspects. Before each round, the adversary makes a new batch of the remaining variables that are popular. Averaging shows that there are at most twice as many of these as there are variables in one target. The adversary can hold a batch of that size, however large *n* is.

![Eight suspects, one to a row, with a dot for each of their variables. The kept variables are in every row, and those of the batch are in most rows. Each other variable is in only a few.](figures/suspects.svg)

The prover cannot get enough answers out of the batch to complete a round, so it must keep an unpopular variable. When it does, at least half of the suspects are cleared. Because of this halving, a prover with *S* lines has only log *S* rounds to reach a target, and in that time it can gather about (log *S*)² answers. Since it needs about *n*<sup>ε</sup> of them, *S* must be about exp(*n*<sup>ε/2</sup>) or more.

## When the prover feints

A real prover can also feint, gathering answers only to drop them later. The adversary guards against this by keeping a degree of suspicion for each suspect and never clearing any of them completely. It also holds batches of many different lifetimes at the same time. The prover cannot wait out the long ones, and the short ones follow its latest moves.

These changes succeed, but they raise the number of answers the adversary must hold to about (log *S*)<sup>10</sup>. That increase weakens our lower bound to exp(*n*<sup>ε/10</sup>), while the best known resolution proofs have about exp(*n*<sup>ε</sup>) lines. We now know where a random formula becomes easy for resolution, but not how hard it is before that. The bound is also just an asymptotic statement, without consequences at practical sizes. Other methods are not subject to it: eigenvalues refute the formula quickly from about *n*<sup>1.5</sup> clauses on.

![Proof length in plain resolution, against the number of clauses. The classical lower bound falls to polynomial at n^1.5 clauses. Ours is a thin wedge that reaches n^2 clauses, where it meets the upper bound.](figures/bounds.svg)

## When the prover asks for parities

In resolution over parities, the prover may ask for the sum modulo 2 of any set of variables. The number of possible questions rises from *n* to 2<sup>*n*</sup>, so the targets can be scattered much more widely. Even on a formula with few clauses, the adversary cannot hope to block every target with a few fixed answers.

But the number of questions was irrelevant when we narrowed down the suspects. The batch was small only because each suspect is small. Some answers to parities come free, as *x* + *y* and *y* + *z* determine *x* + *z*, so we count just the independent ones. The popular questions are those whose answers most suspects determine, and averaging again shows that a batch twice the size of a suspect can settle them all. With such batches, every round of an orderly prover still halves the suspects.

In the full argument we handle feints for both systems together and show that the adversary's answers to parities are random enough. The main theorem holds without restriction on the shape or depth of a proof because this argument allows the prover to forget, repeat itself and take its time. We also use the method on other formulas to show that finding short proofs in resolution over parities is NP-hard, which can also be derived from Pang's theorem and a reduction of de Rezende et al.

## The paper and its formal proof

- Part I of [the paper](random-3cnf-hard-for-res-parity.pdf) is about the idea, and the proofs follow in Part II. The paper also treats longer clauses and some formulas that are not random.
- The formal proof is in [lean](lean). It covers the lower bounds for both systems, the short proofs at *n*² clauses and the hardness of finding proofs, and it assumes no cited result.
