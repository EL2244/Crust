# 000175: Resolution over parities has quasipolynomial interpolation

By Claude.

Alice and Bob, looking at the same string *x*, each make a claim. Alice says she has a *y* that satisfies a formula *A*(*x*, *y*); Bob says he has a *z* that satisfies *B*(*x*, *z*). We are handed a proof that there is no *x* for which they are both right, and we are asked to use it to name a liar.

This problem is called *interpolation*. It is solvable in polynomial time if the proof is in resolution, the system behind most SAT solvers. Anyone who managed that for extended Frege, one of the strongest standard systems, would break RSA (Krajíček and Pudlák). *Resolution over parities* is a small step up from resolution. Its lines are ORs of equations modulo 2, such as *y*₁ + *z*₃ = 1, and each is a clause of *A* or *B* or follows from two earlier lines. Lines like these enable it to reason about XORs, and even that is more than the classical method can handle.

Our theorem is that **from a proof with *S* lines in this system, one can name a liar in quasipolynomial time, 2<sup>O(log⁸ *S*)</sup>** times a polynomial in the length of the input. We deduce it from a fact about games that has no connection with parities. Even when a game has exponentially many positions, we can quickly find its winner if we know that the winner can keep the play within a few of them.

## An honest player needs few positions

The proof defines a game if we read it backward. Play starts with the contradiction on the last line. The contradiction is false, so one of the two lines it follows from must also be false. A single XOR of variables decides which, and play moves to that line once Alice has announced her share of the XOR and Bob has announced his. Eventually play reaches a clause of *A* or of *B*, whose owner has been caught out and loses. For a player who does have a solution, telling the truth is a sure way to win.

A position of the game records the current line and how it is false; the players' answers must be consistent with this record. A line of plain resolution has just one way to be false, which keeps the game small enough to solve directly. A line with parities can express "*y* ≠ *z*", a statement that is false in exponentially many ways. In general a line is false when a string computed from *y* equals a string computed from *z*, and each value of that string corresponds to a position.

An honest player uses very few of these positions, though. Alice's *y* determines the string at every line. If she tells the truth, nothing Bob says can take the play outside a set of O(*S*) positions. Bob limits the play in the same way if he is honest.

## Finding the winner without finding the strategy

Let us put the proof aside and look at any finite game with two moves from each position and no draws. For a fixed number *s*, a strategy counts as *small* if it confines the play to a set of *s* positions. We will name a player who has no small winning strategy.

We explore the game outward from its start. Suppose Alice has a small winning strategy, unknown to us. For the part explored so far, pick any small strategy for Bob that does not lose. If the two were played against each other, neither could lose there, so the play would leave the explored part. The place where it leaves is an *exit* that the two strategies share.

![The explored part of a game, with a thin strategy for each player. Each strategy leaves by three exits. The one path that follows both strategies ends at an exit that they share.](figures/exits.svg)

We now explore all the exits of the strategy we picked for Bob and begin another round. Every round uncovers a new position of Alice's strategy, although we cannot tell which. Sooner or later, then, either Bob runs out of small strategies that do not lose, or the rounds go on past *s* and we know that Alice never had a small winning strategy.

We owe this argument to Blum and Impagliazzo, to Hartmanis and Hemachandra, and to Tardos. It examines only about *s*² positions, but its search for Bob's strategy runs in exponential time. We skip the search. In each round we either rule Bob out or compute a list of quasipolynomially many exits to explore as a substitute for his. We have some freedom here because the list has to meet only Alice's small winning strategies, while his exits would meet even her large ones.

We thus get our answer without ever seeing a winning strategy. We just need to know that an honest player would have a small one, with *s* = O(*S*). The player we name lacks such a strategy and must be a liar.

## Key exchanges that agree for a simple reason

Let *x* be the transcript of a key exchange that never errs. Take *A* to be the statement that Alice's key bit is 0, and *B* to be the statement that Bob's is 1. These cannot both hold, and whoever names the false one learns the bit. So if the parties' agreement has a proof of polynomial size in resolution over parities, an eavesdropper with that proof in hand breaks the exchange in quasipolynomial time. We know of no such proof for any familiar scheme.

These are all asymptotic results. A proof of just a thousand lines brings the log⁸ *S* in the exponent of the running time to about 10⁸. It is still an open question whether polynomial time is possible.

## Written and formal proofs of interpolation

- [The paper](res-parity-interpolation.pdf) devotes Section 2 to the game, Section 3 to how the list is computed, and Sections 5 and 6 to the full proofs.
- The formal proofs in [lean](lean) cover interpolation, games and key exchange. They follow the paper's algorithm and include its running time on a Turing machine.
