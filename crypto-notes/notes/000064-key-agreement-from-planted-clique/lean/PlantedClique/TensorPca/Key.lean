import PlantedClique.TensorPca.Key.AllNetworks
import PlantedClique.TensorPca.Precision

/-!
# Section 14.10. From runs to a key

The key bit of every network is correct, thanks to Alice's private test. For every polynomial bound on Eve, the key bit
of some network is hidden. So the parties multiply the key bits of all the networks that they can afford.

| File | Step |
|-|-|
| `Bit` | Many runs of any kind give a key bit, by a majority vote. |
| `OneNetwork` | How many runs the key bit of a network takes. |
| `AllNetworks` | Which networks the parties use, and why they can afford them. |

The multiplication, with the XOR lemma, is shared with Part II (`tradeoff_of_key_bits`). It takes λ key bits from each
network, where the paper takes `lg λ`. We show that the time is polynomial, and do not count operations. In the code the
security parameter λ is `l`, and `r` is the number of turns that the parties may take.
-/

namespace PlantedClique.Pca

open Complexity Filter

/-- The keys of every network that is used agree, except with negligible probability. No assumption is needed. -/
theorem usedNetworks_correct (C : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ r (H : UsedNetwork r l),
    disagreement (networkBit H.2 H.1.n) ≤ 1 / (l : ℝ) ^ C := by
  have negligible : ∀ᶠ l : ℕ in atTop, 2 * Real.exp (-(l.log2 ^ 2 / 2)) ≤ 1 / (l : ℝ) ^ C := by growth
  filter_upwards [negligible] with l negligible r ⟨k, H⟩
  have large : l.log2 ≤ k.n.sqrt := (Nat.le_add_left _ _).trans k.le_sqrt
  calc disagreement (networkBit H k.n) ≤ 2 * Real.exp (-(k.n.sqrt ^ 2 / 2)) := networkBit_correct H k.n_pos
    _ ≤ 2 * Real.exp (-(l.log2 ^ 2 / 2)) := by gcongr
    _ ≤ 1 / (l : ℝ) ^ C := negligible

/-- **Proposition 14.17.** The key bit of a suitable network is hidden from circuits of size `m ^ C`. Our bound on Eve's
correlation is `O(n⁻⁴)` and not the paper's `O(n⁻⁵)`, because we take `n` times as many runs. -/
theorem networkBit_hidden (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ k ≥ 4, ∀ᶠ n : ℕ in atTop, ∃ H : Network k,
      SignIsHidden (side k n ^ C) (4 / (n : ℝ) ^ 4) ((networkBit H n).map fun o => (o.1, o.2.2)) := by
  obtain ⟨k, nodes, hides⟩ := run_hides odd near C
  obtain ⟨c, positive, correlates⟩ := run_correlates nodes
  have large : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 3 / √n ≤ c ∧ 2 * Real.exp (-(n.sqrt ^ 2 / 2)) ≤ 1 / (n : ℝ) ^ 4 := by growth
  refine ⟨k, nodes, ?_⟩
  filter_upwards [hides, correlates, large] with n ⟨H, hides⟩ correlates ⟨pos, enough, rare⟩
  have strength : 0 < kappa k n := by rw [kappa]; positivity
  -- The network that hides Alice's output also passes her test.
  have passes : 3 / √n * kappa k n ≤ outputCorrelation (Rounded.run H n) :=
    (mul_le_mul_of_nonneg_right enough strength.le).trans (correlates H)
  refine ⟨H, (networkBit_hidden_of_run pos passes hides).mono le_rfl ?_⟩
  calc _ ≤ (n / kappa k n) ^ 2 * (3 * (kappa k n ^ 2 / (n : ℝ) ^ 6)) + 1 / (n : ℝ) ^ 4 := add_le_add le_rfl rare
    _ = 4 / (n : ℝ) ^ 4 := by field_simp; ring

/-- Given enough turns, one of the networks that are used hides its key from circuits of size `l ^ C`. The XOR lemma
needs only the bound 1/4. -/
theorem some_usedNetwork_hides (odd : HardAtOddOrders) (near : HardNearThreshold) (C : ℕ) :
    ∃ r₀, ∀ᶠ l : ℕ in atTop, ∀ r ≥ r₀, ∃ H : UsedNetwork r l,
      SignIsHidden (l ^ C) (1 / 4) ((networkBit H.2 H.1.n).map fun o => (o.1, o.2.2)) := by
  -- Since `l ≤ m²`, it is enough to defeat circuits of size `m ^ (2 C)`.
  let Good (k n : ℕ) : Prop :=
    ∃ H : Network k, SignIsHidden (side k n ^ (2 * C)) (1 / 4) ((networkBit H n).map fun o => (o.1, o.2.2))
  obtain ⟨k, nodes, hides⟩ := networkBit_hidden odd near (2 * C)
  have good : ∀ᶠ n in atTop, Good k n := by
    filter_upwards [hides, (by growth : ∀ᶠ n : ℕ in atTop, 4 / (n : ℝ) ^ 4 ≤ 1 / 4)] with n ⟨H, hidden⟩ small
    exact ⟨H, hidden.mono le_rfl small⟩
  refine ⟨90 * k ^ 2, ?_⟩
  filter_upwards [Nodes.eventually_exists nodes good] with l some r enough
  obtain ⟨used, H, hidden⟩ := some r enough
  exact ⟨⟨used, H⟩, hidden.mono ((Nat.pow_le_pow_left used.le_side_sq C).trans (pow_mul ..).ge) le_rfl⟩

/-- Our version of **Construction 14.18** works: if tensor PCA is hard at odd orders and near the threshold, then more
messages defeat larger circuits. -/
theorem tradeoff (odd : HardAtOddOrders) (near : HardNearThreshold) : Tradeoff :=
  tradeoff_of_key_bits (fun r l (H : UsedNetwork r l) => networkBit H.2 H.1.n)
    (listed := listed_usedNetwork)
    (feasible := fun hl _ => usedNetworks_feasible hl (by ptime) (by ptime))
    (correct := usedNetworks_correct)
    (hidden := some_usedNetwork_hides odd near)

end PlantedClique.Pca
