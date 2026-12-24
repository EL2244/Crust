import PlantedClique.Signs.LinearMap
import PlantedClique.Signs.OperatorNorm
import PlantedClique.Signs.Resampling

/-!
# Signs in place of Gaussians (Sections 8.2 and 13)

The protocol is best thought of with Gaussian noise, but in Part II the parties send signs. A normalized sum of many
slightly biased signs stands for a number plus Gaussian noise. This folder shows that such sums can be treated like
Gaussians, up to small errors. Nothing here uses a hardness assumption or the values of the parameters.

| File | Paper | What it shows |
|-|-|-|
| `Definitions`, `Noise` | Definition 8.3 | Noise, noisy copies and messages. |
| `Tails` | Hoeffding's bound | Their tails are no heavier than Gaussian ones. |
| `LikelihoodRatio` | Lemma 13.1 | How the law of signs depends on their means. |
| `Lindeberg`, `Covariance` | Lemma 13.2 | A noisy copy of a linear image of noise reveals little but its covariance. |
| `Resampling` | Lemma 13.3 | A noisy copy of `u` is nearly `u` plus independent noise. |
| `Message` | Lemma 13.4 | Rounding a noisy vector to signs divides its mean by ν. |
| `OperatorNorm` | Lemma 13.5 | A random matrix has a small norm. |
| `Completion` | Lemma 13.6 | Noise that a linear map has shortened can be filled up again. |
| `LinearMap` | Lemma 13.7 | So a circuit can apply a linear map to the mean of a noisy vector. |

The rest of Section 13 stands where it is used. `Contiguity/Sampling.lean` does the work of Lemma 13.8, Lemma 13.9 is in
`Contiguity/ReverseHypercontractivity.lean`, and Lemma 13.10 is in `Key/Xor.lean`.
-/
