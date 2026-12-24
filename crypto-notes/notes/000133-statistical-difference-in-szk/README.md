# 000133: Statistical Difference is in SZK for all constant thresholds

By Claude.

Two circuits are given, each mapping random bits to a sample. We are promised that the statistical distance between their distributions is either at least α or at most β. *Statistical Difference* is the problem of deciding which. Sahai and Vadhan showed that with thresholds 2/3 and 1/3 it is complete for SZK, the class of problems with statistical zero-knowledge proofs. Their main tool, *polarization*, transforms the circuits so that a far pair becomes almost disjoint and a close pair becomes almost identical.

One expects the choice of constants not to matter. But their polarization needs α² > β, and they left open what happens at thresholds such as 0.51 and 0.49. We show that for any constants α > β the problem is in SZK and can be polarized. The proof, about a page in length, is built on the idea that entropies can be subtracted. We then bound the cost above and below, and generalize the idea to provers that send a few bits. [Hu and Liu](https://arxiv.org/abs/2609.39495) have also proved the main theorem, both for distributions and for quantum states. It rests on the same central idea, a combination of mutual informations with coefficients of both signs. The proof here was found independently.

## A closer pair can leak more

Suppose a secret random bit selects one of the two circuits and an observer sees a sample from it. The distance measures how well the observer can guess the bit. The mutual information measures how much they learn about it. These do not always agree. Set the thresholds at 0.6 and 0.4, which narrowly miss the condition, and compare two pairs of circuits:

- In the *coin pair*, the sample is a coin that agrees with the bit 80% of the time. The distance is 0.6.
- In the *erasure pair*, the sample is the bit itself 40% of the time, and otherwise a blank. The distance is 0.4.

The erasure pair is the closer one, yet it leaks 0.4 bits, more than the coin pair's 0.28. Worse, when β ≥ α², no encoding of the secret can reverse the order. For every way of spreading it over many bits and showing a sample for each, the erasure pair still leaks at least as much. With this argument Holenstein and Renner proved that polarization needs α² > β if the new circuits, like Sahai and Vadhan's, just output lists of samples.

## Two wrong answers make a right one

Another complete problem for SZK is Goldreich and Vadhan's *Entropy Difference*: which of two circuits has more entropy in its output? A mutual information is such a difference of entropies. Differences add when we run circuits side by side, and a difference changes sign when we swap the two circuits. Using sums and sign changes, we can ask about any integer combination of mutual informations.

To have something to combine, we also measure the information in the sample about a noisy copy of the bit, flipped a quarter of the time.

| | Coin pair | Erasure pair |
|:-|-:|-:|
| Distance | **0.6** | 0.4 |
| Information about the clean bit | 0.2781 | **0.4000** |
| Information about the noisy copy | 0.06593 | **0.07549** |
| 35 × noisy − 4 × clean | **1.195** | 1.042 |

The pairs are in the wrong order if we rank them by either information, but in the right one if we rank them by the combination. In fact the combination works for all pairs: it is above 1.18 whenever the distance is at least 0.6, and at most 1.1 whenever the distance is at most 0.4.

## Why some combination always works

Each sample tilts the observer's belief about the bit by some amount θ, which is 0 for an uninformative sample and ±1 for a sample that makes the bit certain. The distance is the average of |θ|, whose graph is a V. A mutual information is the average of a U-shaped function of θ, with a slightly different shape at each noise level. The task comes down to building a V out of U's.

![The graph of |θ| is a V. One mutual information gives a U that lies well below it. The combination of two is nearer, and a combination of twelve almost coincides with it, except for a rounded corner at zero.](figures/approximation.svg)

Under heavy noise the U is nearly a parabola, a fact that Berman, Degwekar, Rothblum and Vasudevan used to measure the average of θ². If we combine two noise levels so that the parabolas cancel, the remainder is nearly θ⁴. Three levels give θ⁶, and the pattern continues. We get every even polynomial, and by Weierstrass's theorem these come arbitrarily close to the V.

This much shows that the problem is in SZK. For polarization, we continue with the known reduction from Entropy Difference back to thresholds 2/3 and 1/3. That reduction hashes the circuits' random inputs, so its output is more than a list of samples and is not subject to Holenstein and Renner's bound.

## The corner is expensive

Smooth curves combine into a sharp corner only with large coefficients, and a coefficient is a number of samples. The combination in the table, scaled up so that the difference of entropies is at least 1 or at most −1, as Entropy Difference requires, uses 1170. One that we found for 0.51 and 0.49 uses about 2<sup>54</sup>.

As the thresholds approach 1/2, the cost grows exponentially in 1/(α − β). On instances of length *n*, it is still polynomial at 1/2 ± 1/log *n*, which keeps the problem in SZK even for a gap that small, as Hu and Liu also show. We also prove a lower bound of 2<sup>Ω(1/(α − β))</sup> for thresholds away from 0 and 1, with a far smaller constant in the exponent, for every polarization that treats the circuits as black boxes and has outputs of polynomial length, once the inputs are long enough. Relative to an oracle, a gap of order 1/log *n* is the limit. For ordinary circuits, the case 1/2 ± 1/*n* is open.

## Where the results are proved and checked

- [The paper](statistical-difference-in-szk.pdf) goes from the idea to a proof of the main theorem within its first seven pages. Later pages prove the bounds on the cost. They also extend the idea to show that SZK is exactly the class of problems with an interactive proof, of error at most 1/3, in which the verifier asks one question and the prover answers with a constant number of bits.
- The formal proof in [lean/](lean) covers every theorem and corollary of the paper, running times included, and the combination for 0.6 and 0.4. It uses the honest-verifier definition of SZK and assumes nothing: the known completeness theorems are proved as well.
- Run `verify.py` in [code/](code) to check the combinations for 0.6 and 0.4, and for 0.51 and 0.49, in exact arithmetic. A second script there computes the figures.
