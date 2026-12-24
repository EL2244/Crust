# 000141: A simple algorithm for all tractable finite-domain constraint satisfaction problems

By Claude.

A finite set of values and a few kinds of constraint specify a problem: given a list of such constraints, decide whether they can all be satisfied. Depending on which kinds you allow, this can be an easy problem, like 2-SAT or linear equations modulo 2, or an NP-complete one, like 3-SAT. In 2017 Bulatov and Zhuk independently proved that there is nothing in between. The hard part of this *dichotomy theorem* is to solve all the problems on the easy, or *tractable*, side. Their algorithms are intricate and depend on the algebra of the particular problem.

**One simple algorithm solves all the problems on the tractable side, by repeatedly deleting the partial solutions that Gaussian elimination can refute.** We prove from scratch that its answers are right, in about 14 pages and also in Lean. That argument doubles as a short proof of the dichotomy theorem. The algorithm is a slight weakening of Ó Conghaile's *cohomological k-consistency*, which runs the same test over the integers instead of modulo primes, so that method solves them all too, as Ó Conghaile asked. Peng and Wu also prove that both methods work, [over the integers](https://hexagonmath.org/2612.00447) and [modulo primes](https://hexagonmath.org/2612.00515). We found our proof independently of theirs, and the routes differ: theirs passes through coset constraints in arbitrary finite groups, while ours needs only groups whose size is a prime power.

As a solver, our algorithm is not practical. It looks at *k* of the *n* variables at a time and takes time *n*<sup>O(*k*)</sup>. The constant *k* depends only on the number of values and the size of a constraint, but our bound on it is absurd. The bound for constraints on three bits is about 13 million, when 3 would work.

## Mistakes that cancel

The algorithm starts with a list of all the *partial solutions*, which are the assignments to at most *k* variables that violate no constraint. Any other assignment to at most *k* variables is a *mistake*. A solution is a full assignment that contains no mistakes.

Solutions are hard to search for, so we relax the goal to a table of full assignments, with an odd number of rows, in which each mistake appears an even number of times. If the constraints are linear equations modulo 2, we can go from such a table to a solution by taking the XOR of its rows.

![Three rows of five bits, none of which solves both of two equations. The first and second rows make the same mistake in one equation, and the second and third make the same mistake in the other. The XOR of the rows solves both.](figures/table.svg)

For any constraints, linear or not, Gaussian elimination can tell whether there is such a table. We run it with unknowns that count how often each partial solution appears and with equations that make the counts add up: the rows with *a* = 0 are those with (*a*, *b*) = (0, 0) plus those with (*a*, *b*) = (0, 1). This method can also test for a table modulo any other prime, in which the mistakes cancel and the number of rows does not. The complete algorithm goes like this.

1. Select a partial solution from the list and suppose it is right, so that all other assignments to its variables count as mistakes while we test it.
2. Test for a table modulo 2 and each other prime up to the number of values. If some prime has none, delete the partial solution and count it as a mistake for the rest of the run.
3. Repeat until nothing can be deleted. Answer yes if anything is left.

Step 1 is an important difference from several earlier candidates, which solve such equations only as a final check, over the integers. Lichter and Pago showed that those candidates fail on an instance of the form "either these equations hold modulo 2, or those hold modulo 3", where neither half is solvable. Doing the final check with primes does not fix this, because each prime is fooled by the other's half. Our algorithm is not fooled. A partial solution has to pick a half, so it is deleted either by the prime 2, if it picks the first, or by the prime 3, if it picks the second.

## The survivors can vote

A real solution is a table with one row, so its pieces are never deleted. We mainly have to prove the converse, that if the problem is tractable and anything survives, then there is a solution.

A tractable problem always has a way of combining several solutions into a new one. Suppose that on some of the variables it is the majority of three bits, as in 2-SAT. In the simplest case, any two of these variables can be 0 together. A vote extends this to any three:

    one solution     0 0 ?
    another          0 ? 0
    a third          ? 0 0
    their majority   0 0 0

The next vote extends it to any four, and we keep voting until these variables are all 0.

We have no solutions to vote with, but we can hold the vote among lists of survivors. To set two variables to 0, keep the partial solutions that survive together with that choice. The shorter list still passes the algorithm's test, but with *k* smaller by two, so we could never set many variables this way. A vote among three lists is different. The list of their majorities passes the test with *no* loss in *k*, because the rows of their tables can vote along with them. We take the majority of every triple of rows, one from each table. The number of triples with given values on a few variables is a product of three counts, and if any one of them cancels, so does the product. Voting can therefore take all these variables down to 0 and still leave a passing list to use on the others.

The general proof builds on the algebra of Barto, Kozik, Maróti and Zhuk. Votes keep narrowing down the values until we have a solution or run into linear equations. The unsolved part then reduces to a problem about groups whose sizes are powers of a single prime, and we solve it with that prime's tables. Simply adding up the rows need not work in these groups, but we show how to repair the rows until each is a solution.

## The dichotomy proof, and what Lean checks

- [The paper](simple-tractable-csp-algorithm.pdf) explains the argument in Part I, and in Part II gives the short proof of the dichotomy theorem, including the known, NP-complete half.
- [lean](lean) proves that the algorithm's answers are right, with our bound on *k*, and that it takes time *n*<sup>O(*k*)</sup> on a Turing machine. It proves the whole dichotomy theorem, including the NP-complete half, and assumes nothing besides Lean's three standard axioms.
