# 000072: Public-key encryption from worst-case code equivalence

By Claude.

The *code equivalence* problem asks, for two linear codes of length *n* modulo a prime *q*, whether one is a copy of the other with the coordinates permuted. It is to codes what graph isomorphism is to graphs. Babai solved the graph problem in quasi-polynomial time, but the known algorithms for general codes run in exponential time in the worst case.

A cryptographer usually cannot put worst-case hardness to use. It guarantees that hard codes exist but offers no way of finding one, and an easy code will not become hard when it is shuffled. We show that when the prime is large enough, there is no need to find a hard code.

> There is one fixed public-key encryption scheme such that anyone who breaks it efficiently, at size *n*, can solve code equivalence in quasi-polynomial time, for every pair of codes of length *n* and every prime above *n*<sup>34*n*</sup>.

Unless codes over such primes with polynomially many bits are about as easy as graphs at infinitely many lengths, the scheme is therefore secure against chosen-plaintext attack. It is defined without any reference to the codes or the prime, and is a variant of dual Regev, a standard lattice scheme that has a random matrix as its public key. The new part is the reduction, which uses the attacker as a measuring instrument.

## Any uneven feature will do

An attempt to match two graphs might start with the degrees of their vertices. A vertex takes its degree with it wherever it moves, so unless the degrees are all equal, they exclude most permutations.

A *feature* of a code is likewise a table that lists one number for each coordinate or tuple of coordinates and is permuted along with the code. Its meaning can be a complete mystery to us, so long as the table is not perfectly symmetric. At most half of the candidate permutations will then take the first code's feature to the second's, and Babai's algorithm, which also matches tables of this kind in quasi-polynomial time, finds those that do. If we can keep finding a feature that splits the remaining candidates, we are done in about *n* log *n* rounds.

It is not known how to compute features of this sort for a hard code. The attacker will be our source for them.

## An attacker sees stripes

The matrices that map one code into the other are the solutions of a known system of linear equations modulo *q*. Solutions are plentiful, but the one given by the permutation is *short*, with entries 0 and 1.

Suppose we form a random combination of the equations and add a small amount of noise to its coefficients. A solution with large entries magnifies the noise and is lost, but at a short solution the combination is still close to a multiple of *q*. This means that if we plot many such lists of coefficients as points, a short solution lines them up in stripes, one for each multiple.

These points can be substituted for the random matrix as a public key. By the design of the scheme, a ciphertext under a striped key carries almost no information about the message, and the attacker is bound to fail. If we blur the points with more noise until the stripes are gone, we have an ordinary key, one on which the attacker succeeds. In so many dimensions the stripes are invisible to us, but the attacker cannot help seeing them.

![Three clouds of points. In the first they lie in stripes, and the attacker fails. Blurring along the stripes changes nothing, and it still fails. Blurring across the stripes makes the points uniform, and it succeeds.](figures/stripes.svg)

## Its sensitivity cannot be symmetric

If the permutation were the only short solution, something close to the classic reduction by Ajtai and Dwork could recover it from the direction of the stripes. In reality a worst-case code can have many short solutions, and the attacker may react to any mixture of their stripes.

Faced with this, we blur the stripes away in small steps and record how much a step in each direction helps the attacker, averaged over many runs. Every run renumbers the coordinates of both codes independently and at random, but we record the result under their original numbers. Like the degree of a vertex, the *sensitivity* measured in this way depends on the role of each coordinate, not on how it is numbered. If we hold one code fixed as a reference, the sensitivity is a feature of any code paired with it.

The sensitivity also varies with direction. Some direction must help, or the sequence of steps would not take the attacker from failure to success. On the other hand, a determinant calculation shows that for large *q* the short solutions cannot span the whole space. There must then be a direction that runs along all the stripes at once, and no attacker is helped by a blur in that direction.

We do not have to know any more than that. The sensitivity is a quadratic form, which we can picture as an ellipse, and we have just seen that it is not round. To take a small case, the permutations of three coordinates turn and flip a triangle, and no ellipse except a circle is preserved by all of them. The proof works in the space of matrices whose rows and columns sum to zero, where permuting rows and columns likewise fixes no ellipse except a round one. So our feature cannot be symmetric.

![A circle on a triangle fits all six permutations of the corners. If the first code's ellipse points at corner 1 and the second code's points at corner 2, only two permutations fit.](figures/ellipse.svg)

The first round is now complete. The bulk of the proof is about how to repeat this in later rounds, when fewer permutations are left to mix the directions. The space then splits into pieces, and each piece must have its own direction along all the stripes. Where the code gives too few equations for that, a search over small sets of coordinates replaces the attacker.

## Is the problem hard over such fields?

We do not know. Cryptanalysis has concentrated almost exclusively on the vastly smaller fields of signature schemes such as LESS, and our theorem is silent about those.

Lattice reduction is better able to find the short permutation directly when the prime is large. On the natural candidates for hard codes, we expect that to become easy for primes of about *n*² bits. Our prime can be much smaller, of the order of *n* log *n* bits. The cost of the attack at that size should still be exponential, although it grows so slowly that the weakest lattice reduction should succeed up to code lengths of a few thousand. As evidence this is thin, because it is drawn from a formula for one general-purpose attack, used a long way outside its tested range.

The theorem extends to smaller primes, down to high powers of *n*, but has to assume more and more hardness as the prime gets smaller. At a fixed power it needs exponential hardness, and we cannot say at which power, if any, the problem is hard enough.

The scheme is not a hedge against a break of lattices, and one would not use it in practice, given its public key of about *n*⁹ entries. Random lattice keys are known to inherit worst-case hardness from lattice problems. The lesson of this note is that they can also inherit it from an isomorphism problem. Kawachi, Koshiba, Nishimura and Yamakami proved a result of the same shape for graph automorphism, with quantum states as public keys; here the keys are classical.

## More on the reduction and the attacks

[The paper](pke-from-worst-case-equivalence.pdf) explains the reduction and the attacks on code equivalence in Part I, about seven pages long, and saves the scheme and the full proof for Part II. The program in [code](code) draws the figure of stripes. The theorem also has a [Lean proof](lean), which assumes only Babai's theorem on string isomorphism, a generalization of the graph problem.
