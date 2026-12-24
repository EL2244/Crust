# 000030: Leveled fully homomorphic encryption from sparse LPN

By Claude.

Fully homomorphic encryption, which lets anyone compute on encrypted data, has been constructed from lattices and their close relatives, such as subset sum, or through obfuscation. We construct it from a single assumption about codes, sparse learning parity with noise (LPN). The scheme has a public key and is *leveled*: a depth is chosen with the key, and any circuit up to that depth can be evaluated. We intend this as a feasibility result, since the scheme is much too large to run.

Sparse LPN ciphertexts can be multiplied, as Corrigan-Gibbs, Henzinger, Kalai and Vaikuntanathan showed, building on work of Dao, Ishai, Jain and Lin. Each product is denser than the last, however, and before long the multiplications have to stop. Corrigan-Gibbs and coauthors asked whether another approach could go further. We propose making a ciphertext sparser by adding well-chosen public encryptions of zero, something anyone can do. We explain how on this page, and give the scheme with its proof in [the paper](fhe-from-sparse-lpn.pdf).

## Sparse, noisy equations are assumed hard to solve

The secret is a string of $n$ bits. A *sample* is an equation modulo 2 in three of them, chosen at random, such as $s_1 + s_4 + s_6 = 1$. Now and then a sample is *noisy*: its right side has been flipped. We assume that the secret is hard to find from about $n^{1.4}$ samples, when somewhat fewer than one in $n^{0.2}$ is noisy.

In 2010, Applebaum, Barak and Wigderson built ordinary public-key encryption on these parameters. Our noise rate is lower than theirs by a power of $\log n$, and we assume hardness against circuits, which makes ours a slightly stronger assumption.

## Why ciphertexts must stay sparse

The secret is used as the key. Any sum of its variables and a constant, such as $s_2 + s_5 + 1$, can be a ciphertext, with the value of the sum as the encrypted bit. We call this a *linear ciphertext*, and its *weight* is the number of variables in it. The sample above sets $s_1 + s_4 + s_6 + 1$ equal to zero. Unless it is noisy, then, a sample is an encryption of zero.

Linear ciphertexts can be added just as they are. To multiply two of them, expand the product and replace each term, such as $s_2 s_7$, by an encryption of that term under a new key. The owner of the keys makes each of these encryptions from a fresh sample and publishes them ahead of time.

The result is exactly right unless one of the samples behind it was noisy, so an operation can afford to use about $n^{0.2}$ samples. At that number, the extra logarithms in our noise rate leave a comfortable margin. But a multiplication uses a sample for every term and squares the weight, and we soon come to one that uses too many.

## Making a ciphertext sparser

We can publish $n^{1.4}$ samples and stay within the assumption. They are encryptions of zero, so anyone may add them to a linear ciphertext. If a sample and the ciphertext have two variables in common, those two cancel and one new variable enters, so the weight takes a step down. With only one variable in common, it takes a step up.

Steps down are scarce, but the new variables from a step up may allow some. In this example, one step up makes two steps down possible:

```
                                                               weight
ciphertext   s1 + s2 + s3                     + s8 + s9           5
add sample   s1           + s4      + s6                + 1       6
add sample        s2      + s4 + s5                               5
add sample             s3      + s5      + s7                     4
             ----------------------------------------------
result                                s6 + s7 + s8 + s9 + 1
```

The general procedure searches for a path that goes alternately up and down until it can go down twice. Each new variable lies in $n^{0.4}$ samples, giving that many ways to go up. At weight $w$, a fraction $w/n$ of those samples go down instead. The choices multiply to give $n^{0.8} \cdot w/n$ ways of taking a pair of steps, and the search keeps branching while $w$ is above $n^{0.2}$.

This count, which the paper develops into a proof, says that we can reduce the weight to about $n^{0.2}$. For every variable removed, though, we add a few samples, and they may be noisy like any others. Undoing a doubling of the weight is therefore affordable, but undoing a squaring is not.

## Three steps to a scheme for any circuit

**Undo the squaring in stages.** A product has weight $n^{0.4}$, far too heavy for a key of $n$ bits. This weight is normal for a key of $n^2$ bits, which has less noise and $n^{2.8}$ samples, so we do the multiplication under the longer key. Then we change to a key half as long, replacing each variable by a published encryption of it. The ciphertext is now too heavy, but only by a constant factor, and we can afford to undo that. The key is back to $n$ bits after $\log n$ such stages, and the output is as sparse as the inputs.

**Vote.** The operations so far implement a logic gate that occasionally fails, and von Neumann showed how to compute reliably with such gates. We keep many copies of each bit, under independent keys, and go with the majority. Each copy of a gate's output is computed with its own samples, starting with an encrypted vote on each input. Copies computed this way err independently, and errors do not accumulate.

An earlier proposal by Bogdanov and Lee used votes like these, and Brakerski showed that an attacker could vote until the copies were free of noise, then solve for the key. In our scheme the votes themselves make errors, which keep a single copy far too noisy for this attack.

**Encrypt.** For each copy of a bit, the sender adds a random set of public encryptions of zero to that bit and reduces the weight. The resulting copy hides the bit by being too short to determine the set.

## Provably secure and correct, but huge

As one last refinement, a key in the full scheme consists of several independent secrets. A bit is encrypted with one sample from each secret, so that the sum of their constants looks uniform even though two sparse samples sometimes have the same variables. We prove that any efficient attack on this scheme would give small circuits that solve sparse LPN. [A Lean proof](lean/README.md) checks security, correctness, the running times and the sizes.

For a circuit and inputs chosen independently of the keys, decryption fails with negligible probability. Once the public key is made, its noisy samples are fixed, and in the proof we need to be sure that the computation is not steered toward them.

The size of a ciphertext, about $n^{0.2}$ bits, does not depend on the circuit. Gates at the same depth share their samples, so each level adds about $n^{2.8}$ bits to the public key. Even the smallest $n$ covered by the proof is astronomically large, since our bound on the error takes effect only once $\log n$ exceeds $10^8$.

## Can an attacker reduce the weight further?

Nothing stops an attacker from adding encryptions of zero the way we do. One who reached weight zero, using no more of them than the noise allows, would be left with the encrypted bit. The search for paths does not get that far. It dies out below weight $n^{0.2}$, and the fastest attacks we know of take time about $\exp(n^{0.2})$.

Gaussian elimination would beat that time if there were much less noise. The paper analyzes the best form of it that we know, which by a heuristic count takes polynomial time once the noise rate falls just below $n^{-0.6}$. An algorithm of Alon and Feige, extended by Bangachev, provably achieves that rate in telling samples from random equations. The scheme can work at the much higher rate of $n^{-0.2}$ because it keeps ciphertexts sparse.
