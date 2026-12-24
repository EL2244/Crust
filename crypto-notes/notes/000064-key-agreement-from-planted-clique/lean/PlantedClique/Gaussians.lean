import PlantedClique.Gaussians.Concentration
import PlantedClique.Gaussians.Density
import PlantedClique.Gaussians.Mixture
import PlantedClique.Gaussians.SignOfCoordinate
import PlantedClique.Gaussians.SingularValues
import PlantedClique.Gaussians.Substitution

/-!
# Textbook facts on Gaussians

Part III of the paper uses many facts on Gaussian vectors and matrices without proof. This folder proves the general
ones that Mathlib and the shared library lack, and does not depend on the protocol. A reader of Part III should know the
definitions in `Experiments`, and that of `MeanLE` in `Averages`, and can look up the rest as it comes.

**A language for experiments.** The shared library's `Law` has finite support. We give Mathlib's probability measures
the same operations, so that a protocol with real coins is written as a chain of draws. Where the paper conditions on
some data, we reorder the draws so that these data come first.

| File | What is there |
|-|-|
| `Experiments`, `Random` | These operations, their rules, and the tactic `flatten`. |
| `Averages`, `RareEvents` | Error terms that are small on average, and events that hardly ever happen. |
| `Mixture` | From real random numbers back to a finite `Law`. |

**Symmetry.** No rotation changes the law of a Gaussian vector. The facts on uniform directions and subspaces all come
from this, with no formula for the measure on a sphere or on the orthogonal group.

| File | What is there |
|-|-|
| `Measurability`, `Polar`, `Isometries` | Linear algebra: the polar factor, reflections and orthonormal frames. |
| `Spheres` | The direction of a spherical vector is uniform, and independent of its length. |
| `Frames` | Only one law of frames is invariant: that of the polar factor of a Gaussian matrix. |
| `Substitution` | Some of the noise can be replaced by fresh noise. |
| `SignOfCoordinate` | What the sign of one component says about a random vector. |

**Concentration.** In high dimension, lengths and other Lipschitz functions are nearly constant.

| File | What is there |
|-|-|
| `SingularValues` | A tall Gaussian matrix has nearly orthonormal columns, once they are scaled. |
| `Concentration` | A function that is Lipschitz on a likely event has Gaussian tails there. |

**Signals in noise.** Adding a signal to Gaussian noise is the same as weighting the noise by a likelihood ratio.

| File | What is there |
|-|-|
| `HermitePolynomials`, `Hermite` | The Taylor series of the ratio in the strength of the signal. |
| `Density` | The likelihood ratio of a whole experiment. |
-/
