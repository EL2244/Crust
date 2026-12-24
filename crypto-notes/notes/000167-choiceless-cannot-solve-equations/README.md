# 000167: Choiceless polynomial time cannot solve linear equations

By Claude.

Gaussian elimination is a quick test of whether a system of linear equations modulo 2 has a solution. At every step it picks a pivot, but these choices have no effect on the answer. This note is about whether a fast algorithm can avoid picking.

The question belongs to the search for a *logic for P*. The object of that search is a programming language able to express every polynomial-time property of graphs and similar structures. Its programs would all run in polynomial time, and their answers could not depend on how the input is numbered.

One candidate is the *choiceless polynomial time* of Blass, Gurevich and Shelah. A choiceless program receives the equations and unknowns in no particular order. Out of them it can build sets, and sets of sets, nested to any depth. The program can count the elements of a set and do the same thing to all of them in parallel, but it cannot pick one. It is considered fast if it runs for polynomially many steps and builds polynomially many sets.

Linear equations show that this candidate is too weak. **Any choiceless program that decides whether *N* linear equations modulo 2 have a solution must in the worst case build a number of sets that is exponential in the cube root of *N*.** The lower bound is valid modulo every prime. OpenAI has also shown that choiceless polynomial time falls short of P, using equations modulo 3 and the same central idea. Building on that work, Sheshadri proved a bound modulo 2 that is exponential in nearly the square root of the input size. Our proof was found independently of Sheshadri's. This note gives one construction that yields an exponential bound for every prime. The last section of the paper describes these works and compares the proofs.

We prove the bound by studying the *symmetries* of a system, which are the renamings of its unknowns that give back the same equations. A program with no way to choose has to respect them all. For every set it builds, it also builds the set's whole *orbit*: everything the symmetries turn that set into. A program can stay fast, then, only by keeping to sets with small orbits. By designing equations whose symmetries do not commute, we make those sets useless.

## A movable contradiction in a grid

Our equations build on a classic construction of Cai, Fürer and Immerman. We place an unknown bit on each edge of an *m* × *m* × *m* grid, and the bits at each vertex are required to sum to 0. Suppose we change one of these sums to 1. The changed sum is the *twist*. Adding all the equations together cancels every edge and leaves 0 = 1, so the twisted system has no solution.

The twist is concealed by giving each edge two unknowns, *x* for its bit and *x*′ for the opposite bit, and not telling the program which is which. For an equation like *x* + *y* + *z* = 0, the system also includes all its variants, like *x*′ + *y* + *z* = 1. Now *flipping* an edge, by exchanging its two unknowns, moves the twist from one end to the other. A *face* consists of the four edges around one little square. Flipping a face is a symmetry, because the system is the same afterwards.

If flipping a face changes a set, that face is an *obstacle* for the set. Suppose each set the program builds has just a few obstacles, far fewer than *m*. A program compares only a few sets at a time, a number that depends on the program but not on the input, so the twist can always be moved away from their obstacles. When the program turns to other sets, the twist can be moved again.

The sets are also unable to detect which route the twist took. Two routes differ by a loop, and flipping a loop has the same effect as flipping all the faces of a surface that fills it in. In three dimensions we can plan the routes so that this surface arches over any obstacles. A program whose sets each have just a few obstacles therefore answers the same way with the twist as without it.

## Long sums with small orbits

Unfortunately, a set with a small orbit can have many obstacles. A nested set can encode a long sum of bits, like the one below, whose obstacles run right across the grid. Yet its orbit under flips has size two, since the most they can do to a sum is change it to its opposite. Dawar, Richerby and Rossman discovered that a choiceless program can use sets like these to add up the equations and derive 0 = 1. This succeeds whenever the program has an order for visiting the vertices. The rows of a grid provide that order, making the classic system too easy.

![One layer of upright edges in the grid, standing like a bed of nails. The sum is over the left half of them. Its obstacles are the faces between the two halves, which form a line from the front of the grid to the back.](figures/sum.svg)

## Commutators make long sums expensive

We make the system harder by adding symmetries. Each face is given a *label*, 0 or 1. Each unknown and equation then gets a separate copy for every way of labeling the faces it lies on. This enlarges the system by a constant factor and creates two new symmetries for each face:

- *U* flips the face, but only in the copies where its label is 1.
- *V* changes the label, exchanging those copies with the others.

In the sequence *U*, *V*, *U*, *V*, each copy has label 1 during exactly one *U*, so the net effect is to flip the face in all the copies. We have written the flip as a *commutator*.

Watch what this does to a set with an orbit of size two. Each of *U* and *V* either swaps the two members or does not. After each has been done twice, the set is back where it started, so the flip does not change it. The set has no obstacles at all! With a few lines of linear algebra, this reasoning extends to larger orbits and shows that **the commutators force a set with *n* obstacles to have an orbit of size at least 2<sup>*n*/2</sup>.**

All the parts of the proof are now in place. A program that detects the twist must build a set with on the order of *m* obstacles, and with it every member of that set's orbit. The cost is exponential in *m*, the side of the cubic grid, which is about the cube root of *N*.

An ordinary computer can break the symmetry, so none of this affects it. It is not yet known whether a logic for P exists. If one does, it has to go beyond choiceless programs. Sheshadri showed that adding linear algebra over finite fields and a checked form of choice is still not enough.

## Full proofs and a choiceless algorithm

- [The paper](choiceless-cannot-solve-equations.pdf) opens with about seven pages on the idea, followed by the complete proof.
- [lean](lean) formally proves the lower bound, and that choiceless polynomial time is not a logic for P.
- [code](code) implements a choiceless algorithm that is fast on the classic system and exponential on ours.
