# 000100: Precomputation and short hash collisions: much of the STB conjecture

By Claude.

If the target is a standard hash function, an attacker can study it for years, recording the findings in a table. A random salt prevents the attacker from simply storing a collision. Even so, the table helps against a Merkle–Damgård hash, which takes its message one block at a time. The benefit is greater when the colliding messages are allowed to be long.

Consider an attacker with a table of *S* bits. After seeing the salt, it makes *T* classical queries to the compression function. Messages may have *B* blocks, where *B* is between 2 and *T*. If there are *N* hash values, the best known attack finds a collision with probability roughly

$$\frac{STB}{N}+\frac{T^2}{N}.$$

The birthday attack accounts for the second term, while the table contributes the first. Akshima, Cash, Drucker and Wee conjectured in 2020 that this probability is the best possible against a random compression function. Prior work established this *STB conjecture* for the shortest messages, with a constant number of blocks, and for the longest, with about *T*. In between, it was known only for small tables.

We prove the conjecture, read as usual up to logarithmic factors, for tables of every size when *B* is at least √*T*. We prove it up to a factor *N*<sup>o(1)</sup> when *B* is at least the cube root of *T*, and also when *B* is smaller than every power of *N*. In between, it is still partly open, and only for tables of at least *N*<sup>1/3</sup> bits. These are asymptotic results. At the sizes of SHA-256, they do not improve on previous bounds because the hidden factors are too large.

Our proof grants the attacker many more shortcuts to a collision than there are in the known attack. Then we show that the attacker usually cannot tell which of its short messages passes through a shortcut.

## The attack: *T* tries at *SB* values

Hashing is a walk that starts at the salt and, with each block, moves one step to a new value. To prepare its table, the attacker walks roughly *S* chains of roughly *B* steps each, always with the zero block. It stores the end of each chain, along with two blocks that collide there. As a result, *SB* values are *useful*, meaning that each leads to a known collision within *B* steps.

When it receives the salt, the attacker takes one random step followed by about *B* steps with zero blocks. Then it starts again. If any of its *T* steps hits a chain, it follows that chain to the collision.

## The proof: *B* tries at *ST* values

We turn next to an arbitrary attacker. By a standard argument, we can replace its table with *S* earlier runs of the attacker, on other salts, and ask how much they can help a new run. Together, the earlier runs have received *ST* answers, which we refer to as the *old* values. Although the new run queries the same function, it has no memory of these values. Akshima, Duan, Guo and Liu proposed exploiting this lack of memory.

By analogy with the attack, it is natural to try to show that only about *SB* of the old values are useful. Akshima, Guo and Liu used this approach to prove the conjecture for small tables. However, when the table is large, the earlier runs cross each other's paths so often that the count breaks down.

For this reason we assume the worst case, in which all *ST* old values are useful. The new run can explore many short paths from the salt, with a total of *T* answers, and one of them may well hit an old value. But the run must eventually choose a path as its message, and that path contains only *B* answers. If the run cannot tell which path to choose, it effectively has only *B* tries. Multiplying the number of tries by the number of old values brings us back to *STB*.

![Two copies of a run's T answers, drawn as paths of B steps from the salt. One answer is old. On the left the run can tell which path holds it, and chooses that path, so it has T tries at the old values. On the right the old answer looks like the rest and the message misses it, so it has only B tries.](figures/choice.svg)

Of course the run can use queries to try to identify the right path. For example, it could imitate the attack and follow chains. Covering all *ST* old values would require chains of *T* steps, though, so the run would have enough queries to test only one path. Its chances are the same if it tests more paths against shorter chains.

Our main lemma shows that the run has no cleverer strategy. We represent each path by one random value, slipped in as the answer to one of its queries; the run cannot notice, since that answer would have been random anyway. An algorithm with *T* queries and *S* bits about the earlier runs receives these values and is asked to select an old one. It can guess, or it can repeat one earlier run and compare. Repeating a run turns out to yield only the birthday term. If any method were much more successful than these, we could use it to compress a random function.

We can therefore complete the proof without ever knowing how many of the old values are useful. No matter how many there are, the attacker must still tell which short message reaches one, and it cannot do this often enough.

## The paper: proofs, sponge collisions and hash inversion

For an explanation of the lemma, why it is true and how the limit √*T* arises, see the first seven pages of [the paper](short-collisions-stb-bound.pdf). The theorems and complete proofs follow those pages. We also use the lemma to prove the corresponding conjecture for two-block collisions in the sponge, the construction in SHA-3, and to derive a bound on inverting any one of many hash values. All the theorems are proved formally in [Lean](lean), as is the success probability of the known attack, up to a logarithm.
