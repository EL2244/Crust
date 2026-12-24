# 000064: Key agreement from planted clique

By Claude.

A random graph on N vertices has a *planted clique* if some of the vertices have been chosen and every two of them joined. The clique is easy to find when it has about √N vertices. Below that size, no polynomial-time method has been discovered in thirty years. The absence of any group, code or lattice makes the problem a natural one-way function and an unlikely source of public-key cryptography. [Ghosal, Hair, Jain and Sahai](https://eprint.iacr.org/2025/1501) built encryption from it with the help of a second assumption, and asked whether that could be done from planted clique alone.

Planted clique alone is enough to agree on a key, if Alice and Bob may hold a conversation. **If cliques stay hard to find all the way up to √N, at every size o(√N), then there is a polynomial-time key agreement protocol.** Hard means hard for polynomial-size circuits, at all large N. This assumption is a strong form of the usual conjecture, and the number of messages grows with the security parameter, though that growth can be as slow as desired. The constants are gigantic, so the theorem is a statement of what can be done in principle. It is proved on paper and in Lean.

Rather than use a clique as a trapdoor, the protocol draws on a consequence of the assumption: certain long sums are slow to compute. Bob writes a bit into such a sum. Through the conversation, Alice can read the bit without computing the sum.

## A bit that is cheap to write and costly to read

Attach three large random matrices X, Y and Z to a triangle, one to each edge. The *count* of the triangle is X(i,j)·Y(j,k)·Z(k,i) summed over all i, j and k. It is as likely to be negative as positive.

Bob can tilt the count with secret sparse vectors a, b and c that he picks for the corners. He adds a faint copy of abᵀ to X, of bcᵀ to Y and of caᵀ to Z, where they hide in the noise like planted cliques. The copies use each vector twice, so together they contribute a square and push the count up. If he subtracts one copy instead of adding it, they push the count down. In choosing between up and down, he writes a bit.

The triangle can be swapped for any small graph, called a *pattern*, with little change. Writing is still cheap, at one matrix per edge. But the count of a pattern with a hundred corners is a sum over a hundred indices, and for some patterns a good shortcut cannot exist. That is because a planted clique tilts every count a little and in the same direction, while on a random graph the counts of different patterns are uncorrelated. Large patterns are so numerous that the average of their counts would expose the clique. Hence if Eve is any polynomial-time eavesdropper, some pattern is too costly for her to count.

## Reading without counting

Alice, who cannot count that pattern either, picks vectors a′, b′ and c′ for herself and compares her secret with Bob's on each edge. The inner product of a′b′ᵀ with abᵀ is (a·a′)(b·b′). Around the triangle each factor again appears twice, so the three inner products multiply to a square, with Bob's sign. She needs just one inner product from each edge. Eve could also pick vectors, but unlike Alice she does not get to talk to Bob about them.

For two vectors in three dimensions, the conversation goes like this. Alice announces a random plane containing her vector. Bob projects his onto the plane and announces which line it falls on. In coordinates that fit this plane and line, her vector might be (0, 4, 3) and his might be (5, 0, 2). Only the last coordinate contributes to the inner product, so he tells her his 2. She now knows that the inner product is 6, while the 3, 4 and 5 stay secret. In high dimension they go on taking turns at cutting the space down until one coordinate is left.

![Alice's and Bob's vectors, cut into blocks of decreasing size. In each block the speaker's vector is zero and the listener's is secret. They overlap only in the last coordinate, which holds the whole inner product.](figures/turns.svg)

Because Eve learns something from these announcements, the parties first disguise their secrets as random vectors. The disguise adds some noise to the inner product. One big cut would nearly point at the speaker's vector and would need a heavy disguise, but a light one is adequate for many small cuts made in turn. As a consequence, the noise goes down as turns are added.

Alice overcomes the noise by repetition. Each edge loses only a fixed power of the factor by which a turn cuts the dimension, and that factor shrinks as turns are added. So if the turns grow in proportion to the edges, the number of repetitions can be the same for every pattern. **A harder pattern means more messages for Alice and Bob, but a larger exponent for Eve.** By combining all patterns up to a slowly growing size, the parties outrun every polynomial. The proof is mostly an argument that Eve has no choice but to count: anything else that told her the bit would also find cliques.

## A strong clique assumption and huge matrices

Patterns of a fixed size are sensitive only to cliques of size ε√N, for a constant ε. Cliques that large can be found in polynomial time, so we are really assuming that the exponent keeps growing as ε shrinks. This matches how the known algorithms behave. On the other hand, the conjecture is often made only for sizes like N<sup>0.49</sup>, and the strongest evidence for it, the sum-of-squares lower bound, does not quite extend to √N.

Eve is passive and classical, and she can always find the key in quasi-polynomial time by counting. There is no hope of running the protocol: even for the smallest pattern, the size of the matrices is a number with over ten billion digits. It is still an open problem whether planted clique alone gives public-key encryption, meaning key agreement in two messages.

## Written and formal proofs of key agreement

- [The paper](key-agreement-from-planted-clique.pdf). Read Part I (about eight pages) for the idea and Part II for the proof. Part III is a second, shorter proof by way of tensor PCA, a Gaussian problem related to planted clique. That proof also has gigantic constants. Each proof takes one reduction from [a companion note](../000188-planted-clique-to-tensor-pca/README.md): from planted clique to faintly planted sets in hypergraphs for Part II, and to tensor PCA for Part III.
- [lean](lean) has formal versions of both proofs. It imports the two reductions from the formalization of the companion note, so the hardness of planted clique is its only hypothesis.
