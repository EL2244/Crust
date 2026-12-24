import ShamirLeakage.AboveOneHalf
import ShamirLeakage.Attacks.HalfCircle
import ShamirLeakage.Attacks.LowThresholds
import ShamirLeakage.Attacks.OtherCodes
import ShamirLeakage.Leakage.Headline
import ShamirLeakage.Leakage.Intersection
import ShamirLeakage.Leakage.Ratios
import ShamirLeakage.Leakage.Repair
import ShamirLeakage.Sanity.Leakage
import ShamirLeakage.Sanity.Relations
import ShamirLeakage.Sanity.Sharing

/-!
# Over a prime field, Shamir's scheme survives a leak from every share

This file gathers the proofs of everything in `Statements`. The theorem that proves `OneBit` is `one_bit`, and so on.
Here is the argument, in the order of Part I of the paper.

**The adversary has relations.** A power of the secret is a weighted sum of powers of the shares (`power_relations`).
Modulo a prime, the linear relation gives her advantage `(2 / π) ^ t` (`base_is_sharp`).

**Her questions can serve few of them.** A bounded function correlates with a short list of phases
(`card_largeSpectrum_le`), and by `list_recovery` few relations take their entries from short lists (`lists_give_few`).
Above one half, Fourier analysis does the rest (`above_one_half`).

**She has nothing else.** This is `expansion`, which is proved by induction on the number of parties.

* Taking derivatives removes `k / 8` parties, and the relations of the derivatives integrate to one relation of higher
  degree (`inverse_of_expansion`).
* They integrate because their coefficients are affine in the direction, and not merely affine up to rounding
  (`coefficients_are_affine`). Rounding errors would make more relations than list recovery allows. That is the
  induction on `ω` in `Affine.Tied.few_spread_out`, the most important step.
* Splitting each function at random leads from one relation to all of them (`Expansion.expansion_of_inverse`).

**The few relations fade.** They are long (`Resilience.large_relations_are_long`), and each share in one costs a factor
(`Resilience.norm_corr_indicator_le`). Together with the expansion, this estimates the probability of every product set
(`few_long_relations`). Summing over the values of the leakage gives `coset_leakage`, then `local_leakage`, and with it
`conjecture`. An adaptive adversary's view is also a product set, which gives `adaptive_leakage` and `repair_bandwidth`.
-/
