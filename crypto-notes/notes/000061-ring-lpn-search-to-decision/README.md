# 000061: Search to decision for low-noise ring-LPN

By Claude.

When random linear equations over bits each have a small, independent chance of being wrong, the problem of solving them is called LPN. For encryption the equations must *look random*. A classic reduction guarantees this if they are hard to *solve*.

Practical schemes such as HQC owe their short keys to the ring version, which works with polynomials modulo X<sup>n</sup> − 1 for a prime n. A *sample* of ring-LPN is one random equation in n secret bits together with its rotations, for a total of n equations. Finding the secret from several samples amounts to decoding a quasi-cyclic code. Cryptographers [have asked](https://eprint.iacr.org/2022/1751) for a reduction in this ring too.

We construct one for every large prime n. **If an algorithm distinguishes samples from random, it can be converted into one that finds the secret, from polynomially many samples with a factor of log n fewer errors.** This holds up to about √n errors per sample, the order used in encryption. Our reduction works by using a distinguisher to lower the error rate to its *square*.

The classic reduction guesses each bit of the secret separately, checking the guess with the distinguisher. In a ring, one must guess the secret modulo an entire factor of the modulus. Although that [has been done](https://eprint.iacr.org/2022/269) for certain rings with small factors, for HQC it would mean guessing all but one bit at the same time. For that reason we set the secret aside and use the distinguisher to select equations that are right.

## Flip an equation and look for the error

Let p be the fraction of equations that are wrong, and assume we have an error detector that can be pointed at one position of a sample. The detector is allowed to be a poor one that misses most errors and is sometimes set off by errors elsewhere in the sample. However, it must be about 1/p times likelier to fire at a position with an error than at one without.

Since we cannot correct errors with a detector like this, we use it backwards. We flip the right-hand side of an equation. If the detector now fires there, we keep the original equation.

![If an equation is right, flipping it makes an error that the detector can find. If it is wrong, flipping it removes the error, and only a false alarm makes the detector fire.](figures/flip.svg)

In a right equation the flip creates an error for the detector to find, whereas in a wrong equation it removes the error. This means that a wrong equation is not kept unless two accidents happen at the same position, an error and then a false alarm. The error rate among the kept equations is roughly p².

When there are √n errors per sample, p² is 1/n. At that rate there is a reasonable chance that n kept equations will all be right and Gaussian elimination will find the secret. This calculation also puts the limit of the method near √n: because the kept equations are no longer rotations of one another, we cannot square again.

## Every distinguisher gives a detector at least that good

A sample with enough errors would be random, so a distinguisher must be sensitive to errors. We take advantage of this by experimenting with the distinguisher on samples of our own. We flip one position, against many backgrounds of errors, and record how that changes the answers. This record is the position's *fingerprint*. A position of a real sample is tested by adding background errors to the sample and looking for that fingerprint in the answers.

Since a flip cancels a background error only at its own position, the fingerprints are not all the same. Avoiding false alarms requires more than that. All of the fingerprints must be very different, even though we do not get to design the distinguisher.

We achieve this with the help of the ring. If we multiply all the samples by a power of X, or substitute a power of X for X in them, they are still samples, but their errors have moved. Because n is prime, these moves can take **any two positions to any other two**. Hence a random move before every call ensures that no two fingerprints are more alike than any other two, and that they are nearly orthogonal after we subtract the part they all share. As a result, an error can resemble only a few of the n fingerprints, and false alarms are rare.

The solver needs samples with fewer errors because of this experiment. Unless most of the errors in the distinguisher's input are ones we add, the unknown ones could drown out the fingerprint. At √n errors, making enough room for ours costs the factor of log n. At smaller powers of n the factor is only a constant.

## How close this comes to HQC

Our method of squaring the error rate also applies to HQC's own decision problems, which have only a few samples. For these the solver requires a large constant number of samples, and its errors are fewer by a large constant times log n. All of this is asymptotic, though. The reduction is extremely slow: even with many samples, our bound is about n<sup>14</sup>(ℓ/ε)<sup>8</sup> calls to a distinguisher with advantage ε on ℓ samples. At HQC's real sizes, so few errors remain after dividing by log n that the secret is easy to find anyway.

[The paper](ring-lpn-search-to-decision.pdf) devotes its first three sections to the idea before moving on to the proofs. The reductions and their polynomial running times are also proved in [Lean](lean/README.md).
