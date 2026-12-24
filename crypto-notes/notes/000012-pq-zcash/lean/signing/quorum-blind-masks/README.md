# Quorum-blind masks

These files prove Theorems 1 and 2 of [Masking Shamir shares without naming a quorum](../../../notes/signing/quorum-blind-masks.md). All names are in the namespace `Masks`.

[Model.lean](Model.lean) has the model of Section 1. A `Scheme` assigns each member a nonzero point and an answer, linear in the member's share and in the masks it holds. Each context has its own masks, and the coefficients may depend on the context. An `Adversary` is a deterministic strategy that asks and corrupts, each step chosen after the replies so far, and a corrupted member shows its share and its masks for all contexts. `Open` asks for linear maps that recover the secrets from any $t$ answers. `Hide` and `Only` count the sharings and masks that lead to a given transcript. For a finite field and finitely many contexts, equal counts are equal probabilities, and a randomized adversary is a mixture of deterministic ones. The secrets and $t-1$ corrupt shares fix the sharing, so Only has content for at most $t-2$ corruptions.

[Construction.lean](Construction.lean) defines `blind`, the scheme of Section 2 for one block of secrets. It has one mask for each set of $g$ members, and writes $g\ge 2$ as $k+2$. Shares and answers are alternating forms, as in the page's proof, and their lengths are the dimensions of these spaces.

| Theorem | File | Statement |
|-|-|-|
| `ideal_masks` | [IdealMasks.lean](IdealMasks.lean) | Theorem 1: `blind` has Open, and Hide and Only with up to $t-1$ adaptive corruptions |
| `rate` | [IdealMasks.lean](IdealMasks.lean) | Shares have dimension $L=\binom{e}{g-2}$, and answers have a dimension $o$ with $`L(e+1)=(g-1)\,o`$ |
| `Scheme.lower_bound_only`, `Scheme.lower_bound_hide` | [LowerBound.lean](LowerBound.lean) | Theorem 2(a) and (b), for finite $K$ and finitely many contexts and masks. Case (b) needs only two contexts with the same coefficients |
| `blind_tight` | [Instances.lean](Instances.lean) | `blind` meets the hypotheses of Theorem 2 with equality |
| `fourteen_of_twenty` | [Instances.lean](Instances.lean) | Theorem 1 at 14 of 20 and $g=3$, over the field of 256 elements, where $L=6$ and $o=21$ |
| `tight_fourteen` | [Instances.lean](Instances.lean) | With two contexts, that scheme meets the hypotheses of both cases of Theorem 2 |
| `bare_open`, `bare_fails` | [Instances.lean](Instances.lean) | Unmasked shares have Open, and with two contexts over a finite field fail both Hide and Only with $t-2$ corruptions |

[Runs.lean](Runs.lean) passes from shifts of the masks to adaptive adversaries.
