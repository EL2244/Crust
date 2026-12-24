# 000213: A proof of the additive basis conjecture

By Claude.

The vectors of n integers modulo p, where p is a prime, form the space Z<sub>p</sub><sup>n</sup>. Pool the vectors from several bases of this space, keeping any repeats. Must every vector in the space be a *subset sum* of the pool, a combination whose coefficients are all 0 or 1?

If the bases are all the same, then p − 1 of them are enough, since a vector used k times has the coefficient k. Different bases do not always fit together so well, and conceivably the number needed grows without limit as the dimension increases. In 1992 Jaeger, Linial, Payan and Tarsi conjectured that this number stays bounded. Alon, Linial and Meshulam showed that it is at most O(p log n). The case p = 3 was recently settled by Yu, and this note proves the conjecture for every prime.

> **Theorem.** In any dimension, every vector is a subset sum of any 2(p − 1) bases.

The statement is also true for vectors of integers modulo a prime power q, with 2(q − 1) bases. The proof is three pages long and has been formalized in Lean.

## Vanishing products reveal periods

A classical device for recording subset sums is to attach to each vector v a symbol X<sup>v</sup>, with the rule X<sup>v</sup>X<sup>w</sup> = X<sup>v+w</sup>. Choose some vectors from the pool and expand the *product* of their factors X<sup>v</sup> − 1, with coefficients modulo p. If a term X<sup>w</sup> has a nonzero coefficient, then w is a subset sum, and we say that the product *covers* w.

The coefficients can be drawn at the points of the space. In this picture, a new factor shifts them by v and subtracts the originals. If the difference is zero, then v must have been a period of the product. Being periodic, the product covered a full line in that direction. The grids below show this happening to three vectors a, b, c in the plane modulo 3, when we try a fourth vector d.

![Five 3 by 3 grids show the coefficients of a product modulo 3, as the factors for a = (1,0), b = (0,1), c = (1,1) and d = (1,−1) are multiplied in. After a, b and c the product covers two of the three lines in the direction d. The factor for d makes it zero.](figures/product.svg)

We build a product greedily and stop when any further factor would make it zero. A lemma of Olson limits a nonzero product to p − 1 factors per dimension, so at least half of the pool is left over. Every leftover vector is a period. If the leftovers span the space, then the product covers everything, as required.

## The second product takes from the first

The span of the leftovers can also be a smaller subspace H. Then we have covered a translate of H, which we want to move onto all the other translates by adding further vectors. Modulo H this is the same problem over again, to be solved with a second product.

We cannot build that product from the leftovers, because they are all zero modulo H. Every vector the second product could use has gone into the first. Bringing in more bases for each new product is possible, but it leads to the old factor of log n.

The key to our proof is that **the second product may take what it needs from the first.** The first is still nonzero without those factors. It then takes from the leftovers until every remaining leftover is once again a period.

A small example is the pool containing the vectors a, b, c above and three copies of d. The first product loses a and b, but by refilling with d it still covers a line in that direction. The freed vectors a and b can move this line across the whole plane.

![Three stages for the pool a, b, c, d, d, d, drawn on three levels. At first a, b and c are in the first product, and the copies of d are left over. Next a and b move up to the second product. Then two copies of d move up to the first.](figures/levels.svg)

If the second product also gets stuck before its job is done, we need a third to take from it. In general there is a stack of products arranged on levels. Each works modulo the directions that the earlier ones handle, and each takes as much as it can from the level below. When no more vectors can move, each product has the vectors just below it as periods, and the products collectively handle every direction. Any target is then reached by adding one subset sum from each level.

## With enough bases, the taking stops

Every move is upward, so the process can go wrong in just one way: some vectors might climb forever. Those that stay behind would then fail to span the space, so every basis would have at least one climber for each missing dimension. But there are few places for the climbers. Their odd levels combine into a single product that is nonzero modulo the span of those left behind, so Olson's lemma limits them to p − 1 vectors for each missing dimension, and the same holds for their even levels. With enough bases, these limits let nothing escape. Their sum is the 2(p − 1) in the theorem.

## Questions about the factor 2 and the modulus 6

When p is odd, an example shows that p − 1 bases can fail, so the exact number needed lies between p and 2(p − 1). Olson's lemma is false modulo 6, and for that modulus we do not know whether any fixed number of bases is enough. Finally, a product can have p<sup>n</sup> terms, too many for the proof to give a fast way of finding the subset.

## The full proof, and more on permanents and flows

- [The paper](additive-basis-conjecture-proof.pdf) contains the idea and the proof, as well as extensions of the theorem to permanents and to other sets of coefficients.
- The formal proofs of the theorem, the lower bound and all the extensions are in [lean](lean).
- The conjecture arose in the study of flows in graphs, where the bases are spanning trees. Jafari recently proved that p bases of this kind are enough, and [a companion note](../000215-modulo-orientations-from-networks/README.md) gives another proof.
