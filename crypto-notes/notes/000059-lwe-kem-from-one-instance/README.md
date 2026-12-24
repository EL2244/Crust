# 000059: Making one LWE instance look like many

By Claude.

In learning with errors (LWE), you have a set of noisy linear equations and want to find the secret behind them. An eavesdropper might manage to break an LWE encryption scheme, but only once in 2<sup>80</sup> tries. That is still much better than guessing a 128-bit key, so a security proof cannot ignore her. Yet she does not seem to help in *solving* LWE. If you try her on the instance in front of you, she will simply fail. Faced with this, the usual proofs make the stronger assumption that nobody can tell LWE from random, even with a tiny advantage.

We show that if the scheme's secrets are all shuffles of one fixed list, security can be proved just by assuming that LWE is hard to solve. Our scheme, which is related to FrodoKEM, has secrets of this form. **In the smallest of our three parameter sets, an eavesdropper who recovers its message with a tiny probability *p*, down to 2<sup>−240</sup>, can be used to solve one ordinary LWE instance, half of the time, in about 2<sup>35</sup>/*p* runs.**

The instance's secret has 2,896 entries, and there are only 3,112 equations. Regev's classic reduction would need new equations for every run, but we reuse the same ones, disguising them each time.

## Questioning the attacker

We will count the noise among the unknowns, beside the secret. From this point of view, an LWE instance is a system of exact linear equations, with a solution that is small in every entry. Keys and ciphertexts are built from such systems, so we can give ours to the attacker as part of one.

We check a guess at one entry of the solution by changing the system: we add a random vector to that entry's column, and the guess times the same vector to the right-hand side. The change is designed so that a right guess preserves the solution and a wrong one makes the system random. Over many runs, the attacker succeeds most often with the right guess.

But her successes might all come from a few special solutions, or a few special matrices. That means we need a new solution and a new matrix in every run, though we start with only one of each.

## Shuffle, pad and mix

**Shuffling gives a new solution.** The equation 3*x* + 5*y* + 2*z* = 1 has the small solution (1, 0, −1). If we reorder the coefficients and negate one, the equation reads 5*x* − 2*y* + 3*z* = 1 and has the solution (0, 1, 1). We did not need to know the solution to do that. We take the scheme's secrets to be shuffles of one list, with random signs, so that these moves can change any one of them into any other.

**Padding completes the list.** An ordinary LWE instance has independent entries, so its solution is not a shuffle of that list. It might have a few extra zeros, for instance, or be a few ones short. To get the counts right, we begin with a slightly smaller instance, like a deck with some cards missing, and add the missing entries ourselves before we shuffle:

| Number of entries equal to | 0 | ±1 | ±2 | ±3 |
|:-|-:|-:|-:|-:|
| in our instance, say | 1,890 | 2,801 | 1,131 | 186 |
| **in the padding** | **26** | **55** | **31** | **24** |
| in the scheme's list | 1,916 | 2,856 | 1,162 | 210 |

A little over half of all instances can be completed like this. We cannot see which entries are missing, but with fewer than half a million possibilities, we can try them all and keep the one that makes the attacker most successful.

**Mixing gives a new matrix.** Our system has 24 more equations than the scheme needs. In each run we add random combinations of these spare equations to the others. The noise does not grow, because we count it among the unknowns, and adding equations leaves their solution unchanged. The new matrices are closely related to each other, but the attacker sees only one at a time, and we prove that they work as well as independent ones. The step is borrowed from [ShannonKEM](../000021-shannonkem-from-random-codes/README.md), which gives a similar proof for binary codes. [Couteau, Melissaris and Sajith](https://arxiv.org/abs/2611.04680) mix equations similarly, for square systems without noise.

![A system of linear equations, with its solution written above the columns. A few columns of padding are appended, and then all the columns are shuffled together. A few spare equations at the bottom are mixed into the others.](figures/disguise.svg)

## The 35-bit loss, and why FrodoKEM is not covered

The factor 2<sup>35</sup>, which includes trying all the paddings, means that solving LWE has to be 35 bits harder than the security we want for one ciphertext. That security is against finding the whole message. Guessing part of it is not covered, so the message is meant to be hashed into a key. If the attacker is quantum, the hashing step loses more bits. The solver is non-uniform: it is told *p*, and at which of the 32 steps of a hybrid argument her chance drops.

A key and a ciphertext total 160 kB, compared with 19 kB for FrodoKEM. We were not aiming to make them small. The parameters are very cautious and were chosen for [a hybrid KEM](../000024-eitherkem-decoding-or-lwe/README.md) that has this scheme as one component and protects it against chosen ciphertexts.

The shuffled secrets and a prime modulus are essential to the proof, so it does not apply to FrodoKEM itself. Schemes over rings are also outside its scope, because a shuffle would destroy their structure.

## The scheme, its proofs and the numerical checks

- [The paper](lwe-kem-from-one-instance.pdf) takes you through the idea, the specification of the scheme, and the proofs for three parameter sets.
- [lean](lean) formally proves the whole reduction, from an eavesdropper to a solver for LWE, with the same constants and in the same cost model, which counts every gate and hard-wires the coins.
- [code](code) checks the numerical steps.
