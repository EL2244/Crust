# 000217: Slicing every edge of the hypercube takes nearly n hyperplanes

By Claude.

Three flat cuts, halving a cube in each direction, pass through all twelve of its edges. In the *n*-dimensional cube, the corresponding *n* hyperplanes slice every edge. A hyperplane is said to *slice* an edge when the two ends lie strictly on opposite sides of it. The question is whether the number of hyperplanes can be greatly reduced by tilting them in the right way.

The best known arrangement reduces the number slightly, to about 4*n*/5. The problem of how low it can go dates from 1971. Recent advances by Yehuda and Yehudayoff, by Klein, and by Sauermann and Xu put the lower bound at roughly *n*<sup>0.68</sup>. Xie then raised the exponent to 1, and Wang and Zhang reached *n*/log *n*.

In this note we prove that **at least a constant times *n*/log *n* hyperplanes are required to slice every edge**. We get it from a more general fact: any *m* ≥ 2 hyperplanes leave some vertex on at most a constant times *m* log *m* sliced edges. Wang and Zhang have also proved the *n*/log *n* bound, weighting the vertices by the same random product. Our proof was found independently of theirs. The proof is two pages long, and the theorem has been checked in Lean.

## The search for a missed edge

Given too few hyperplanes, we must find an edge missed by all of them. Choosing an edge uniformly at random does not work. The vertices are the strings of *n* bits, nearly all of which have roughly as many ones as zeros. As a result, a thin stack of parallel hyperplanes through the middle slices almost everything. The stack can slice 95% of the edges with 20 hyperplanes in 100 dimensions, and with only about 2√*n* in general.

For this reason, our random choice will depend on the hyperplanes. After nudging them off the vertices if necessary, we form at each vertex the product of its signed distances to all of them. If there are *m* hyperplanes, this product is a polynomial *P* of degree *m*. We pick a vertex with probability proportional to *P*². In the example, this concentrates the probability on the rare vertices well clear of the stack.

![The number of ones in a random vertex of the 100-dimensional cube. A uniform vertex has about 50 and lies among the 20 hyperplanes. A vertex weighted by P² has about 20 or about 80, far from all of them.](figures/layers.svg)

For a general arrangement, we use the fact that a low-degree polynomial cannot change sign much in the places where it is large. More precisely, a line of Fourier analysis shows that on average *P* changes sign along at most 2*m* of the *n* edges at our random vertex.

Since crossing one hyperplane changes the sign of *P*, this bound proves the result if no edge is sliced more than once. In that case some vertex has at most 2*m* sliced edges, and one of its edges is missed unless *m* is at least *n*/2.

## Edges that are sliced twice

The hard case arises when two hyperplanes slice the same edge. Because the two changes of sign cancel, that edge is hidden from our count.

The change of sign reappears if we divide *P* by the distance to one of the two hyperplanes. The division also shifts the probability toward that hyperplane, and both ends of the edge are close to it. Thanks to this shift, the quotient usually gives the edge enough weight to be counted. The exceptions, where the quotient puts nearly all its weight in a thin slab around the hyperplane, are treated in a separate lemma.

![A square cut by two lines, which both slice the bottom edge. The product of the two distances is positive at both ends of that edge. After dividing by one distance, its ends have opposite signs, and both are more likely than before.](figures/square.svg)

*Both lines slice the bottom edge. Changes of sign are drawn as thick edges. Likelier vertices have larger dots.*

Unfortunately, the quotient we need varies from edge to edge, and there is one for each of the *m* hyperplanes. If we allow 2*m* changes of sign per quotient, we end up with a bound of about *m*² sliced edges at our vertex, when we were hoping for about *m*.

## Random powers of the distances

We avoid this problem by raising each distance to a random power before multiplying. Each power starts at a high value such as 10 and gets a coin of its own. We toss the coin until the first head, lowering the power by 1 for each tail.

When we divide by a distance, its 10th power becomes a 9th, or its 9th becomes an 8th. The effect is identical to tossing one extra tail, and one extra tail reduces the probability by only a factor of 2. This removes the need to sum over the quotients. Their changes of sign are already included when we average the changes of sign of *P* over the coin tosses. We conclude that at some vertex the number of sliced edges, hidden or not, is at most a constant times the degree of *P*.

Since we cannot divide by a factor that is not there, the starting value must be high enough to make it unlikely that any of the *m* powers falls all the way to zero. The longest of *m* runs of tails is about log *m*. If we start slightly above that, the polynomial for *m* hyperplanes has degree roughly *m* log *m*. The theorem follows because this degree must be at least of order *n* when the hyperplanes slice every edge.

The exact bound is *n*/(49⌈log₂ *n*⌉), so the result is weak in small dimensions. Wang and Zhang have a better constant, and with small changes their proof also gives the more general fact. It is an open problem whether the logarithm can be removed.

## Computing parity with threshold gates

A threshold gate tests whether a weighted sum of bits exceeds a threshold. This means that the vertices it accepts are separated from the others by a hyperplane. The parity of the bits, which changes along every edge of the cube, can be determined from a layer of these gates only if their hyperplanes slice every edge. The textbook circuit of depth two for parity has about *n* gates and *n*² wires. Our theorem and a short argument of Paturi and Saks show that no circuit of depth two, even with arbitrary weights, improves on either number by more than a logarithmic factor.

## Full proofs for slicing and parity

- [The paper](hypercube-slicing-lower-bound.pdf) contains an account of the idea (Section 2), the proof of the theorem (Section 3) and the application to parity (Section 4).
- The slicing theorem and the bounds for parity in depth two are formally proved in the [lean](lean) folder.
- [A companion note](../000147-parity-threshold-circuit-size/README.md) develops the method for deeper circuits.
