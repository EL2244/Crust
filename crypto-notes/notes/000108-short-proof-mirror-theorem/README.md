# 000108: A short proof of Patarin's mirror theorem

By Claude.

Some points are thrown at random into a group with N elements, such as the bit strings of some length under XOR. The birthday problem is to find the probability that no two collide. In a variant of it, we glue the points into small rigid sets, by prescribing the differences between the points of each set, and throw those sets. According to the mirror theorem, gluing can only help.

> If the cubes of the sizes of the sets add up to at most N/8, then the sets are at least as likely to avoid a collision as the loose points were, whatever their shapes.

In 2003 Patarin conjectured a statement like this, on which many security proofs depend. It went almost twenty years without a complete proof, until Cogliati, Dutta, Nandi, Patarin and Saha found one for bit strings by a careful induction (EUROCRYPT 2023). We replace the induction by placing the sets greedily, one after another, and get a proof that is five pages long and works in every finite group.

## Glued points in a security proof

From a secret random permutation π, define f(x) = π(0‖x) ⊕ π(1‖x). Is f a good random function? By prescribing the difference between two values of π, each output glues two points together. Since π is a permutation, none of these points may collide.

One obvious flaw of f is that it never outputs zero. By the mirror theorem, on up to N/64 distinct inputs, every list of non-zero outputs is at least as likely for f as for a random function. Consequently, the best an attacker can do is watch for a zero, even with N/64 queries, far beyond the birthday bound of √N.

## Why Patarin expected gluing to help

Each set in this example is a *rod*, whose two ends have a given difference. Imagine that we are throwing the rods one at a time and have not had a collision yet. We compare the next rod with two loose points, ignoring constant factors.

The rod gets a head start of 1/N from the fact that its ends cannot hit each other. Earlier rods block each end exactly as often as they would block a loose point, so the rest of the comparison depends on how often both ends are blocked together. We want this to happen as often as possible: it means that two collisions spoil only one throw.

![Three ways for earlier rods to block both ends of a new rod. Usually two rods block one end each. A repeat, which is a rod with the same difference, blocks both ends alone. Two rods that form a triangle with the new one cannot block one end each, because their other ends would collide.](figures/rods.svg)

The usual way to block both ends is with two earlier rods, one at each end, and it should be about as common for the new rod as for loose points. A *repeat* (an earlier rod with the same difference), however, can block both ends alone. The new rod gains another 1/N from each repeat.

A loss occurs when two earlier rods form a *triangle* with the new one, meaning that their differences sum to its difference. They can never block one end each, as that would make their other ends collide. The loss is 1/N² per triangle.

The number of triangles is limited, though, because two sides determine the third. Specifically, if there are q rods and each difference in use occurs r times, the last rod is in at most qr triangles. It loses at most qr/N² to them and gains r/N from its head start and its repeats. The gain exceeds the loss whenever q is a small fraction of N.

## Place the sets greedily

The count above treats the earlier rods as almost independent and for that reason is not a proof. The assumption that none of them collide makes each rod's position depend on all the others, and our margin for error is as small as 1/N. The earlier proofs keep track of this dependence with a recursion.

We avoid it by placing each set at a random position that is still free and leaving it there for good. The sets end up with the wrong distribution, but that is not a problem. At each step, note what fraction of the positions were free. The product of these fractions, averaged over all runs, is exactly the probability we are looking for. The reason is that each outcome of the greedy process is more likely than the same outcome of a free throw, by exactly the inverse of that product.

In this process a set can influence only the sets that follow it. It is rare for a set to be in the way of a later one, and even rarer for the displaced set to displace a third. All these effects therefore form a geometric series, with the triangles as its leading term. The gains are larger than the entire series. The argument does not rely on any special property of XOR.

If we place the largest sets first, one added benefit is that each set counts at its actual size. The earlier theorem treats every set as if it were the largest, with the result that a few large sets can shrink the number of queries that a security proof allows by a logarithmic factor. For sets of equal size, the two theorems cover about the same range.

## The cubes are necessary

The sizes are cubed in the theorem because large sets can form many more triangles. In a plane, for instance, almost any three lines form a triangle. The bit strings can be divided into finite planes to produce counterexamples, with arbitrarily long lines, whose cubes sum to just 20N. So the cubes cannot be replaced by any lower power. In particular, a version of the theorem in print with a linear condition on the largest size, which effectively uses squares, is false for large sets. These counterexamples do not translate into an attack on a construction.

The greedy argument is explained in [the paper](short-proof-mirror-theorem.pdf), ahead of the complete proofs. There you will also find versions of the theorem for several permutations and for forbidden differences, along with Encrypted Davies–Meyer as a worked example. [A short program](code) checks the constants and an explicit counterexample, and all the theorems are proved in [Lean](lean).
