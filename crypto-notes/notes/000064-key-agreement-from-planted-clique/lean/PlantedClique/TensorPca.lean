import PlantedClique.Gaussians
import PlantedClique.NearThreshold
import PlantedClique.TensorPca.Key

/-!
# Part III. Key agreement from tensor PCA

The hard sum is now the contraction of a network, and the parties exchange Gaussian matrices and subspaces. There are no
decoys. The two outputs of a run have a tiny correlation, of order κ, and Eve's correlation with Alice's output is much
smaller than κ². So a little more than 1 / κ² runs convey a key bit to Bob, and almost nothing to Eve.

The files of `TensorPca` are best read in this order. One that has a folder of the same name is the guide to it.

| Files | Section | What happens there |
|-|-|-|
| `Networks`, `Protocol` | 14.1–14.3 | The parameters, and one run in exact real arithmetic. |
| `Signals` | 14.2 | Averaging over a signal gives the contraction. |
| `Tame` | 14.4 | A random vector is tame if a reduction can make it from an instance of tensor PCA. |
| `Turns`, `Spikes` | 14.4 | The turns keep the inner product, and leave what each party has hidden tame. |
| `LowDegrees` | 14.5 | On a tame signal, an efficient test is nearly a polynomial of low degree. |
| `HardNetwork` | 14.6 | Some contraction is hard. |
| `OneRun` | 14.7 | A real run is a weighted run on pure noise, and Alice's filter leaves one term of it. |
| `Correctness` | 14.7 | The two outputs are correlated. |
| `Security` | 14.8 | Eve can do no better than contract. |
| `Precision` | 14.9 | The same holds for a run in finite precision. |
| `Key` | 14.10 | Many runs give a key bit, and the parties use all networks at once. |

The textbook facts that these use, and the language for experiments with real coins, are in `Gaussians.lean`. The digits
that circuits read are dealt with in `Tests` and `Solvers`, with help from `Numerals`, `Affine` and `RandomMeans`.
-/

namespace PlantedClique

/-- If tensor PCA is hard, then more messages defeat larger circuits. -/
theorem tradeoff_of_tensor_pca (assumption : TensorPcaAssumption) : Tradeoff :=
  have ⟨odd, near⟩ := two_consequences assumption
  Pca.tradeoff odd near

end PlantedClique
