import LinearLength.Blocks.Explicit
import LinearLength.Blocks.Multipliers
import LinearLength.Parameters
import LinearLength.Statements.Sections

/-!
# Sparse blocks with multipliers (Proposition 3.3)

The hypergraph is `H (q, 15, m)`, from note 000203 on Tanner codes.

* `Shape` has its parts, degree and size, and deduces sparsity from the absence of short cycles.
* `Multipliers` shows that the functions of degree less than `4 q / h` around every unknown are large everywhere.
* `Explicit` computes the hypergraph and a basis of these functions.
-/

namespace LinearLength
open Complexity Blocks

/-- **Proposition 3.3.** -/
theorem blocks_with_multipliers : BlocksWithMultipliers := by
  intro j two θ h q H
  have field : Fintype.card (GF (15 * j)) = q := (GF.card_eq (by omega)).trans (pow_mul' ..)
  have large : 3 ≤ h := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos two)
  have explicit : AreExplicit H (multipliers θ h) :=
    (computed θ _ _ .paddedBy_self (PTime.paddedBy_bound _).pbound).areExplicit fun _ => two_pow_le_M θ
  refine ⟨fun m => ⟨isPartite, fun v => (card_edgesAt v).trans field⟩,
    fun m two => ⟨two_pow_le_M θ two, field ▸ M_le θ m⟩, exists_isSparse θ, multipliers θ h, fun m => ?_, explicit⟩
  exact Nat.cast_pow (α := ℝ) h 15 ▸ hasMultipliers θ large field m

/-- Since `h ≥ 120 / ψ`, the hypergraphs of the scheme have `(1 / q, ψ / 2)`-multipliers. -/
theorem Directions.hasMultipliers {η : ℝ} (θ : Directions η) (nonneg : 0 ≤ η) (below : η < 1) (m : ℕ) :
    (blocks θ m).HasMultipliers (Blocks.multipliers θ (2 ^ logh η) m) (1 / 2 ^ logq η) (ψ η / 2) := by
  have three : 3 ≤ 2 ^ logh η := le_trans (by linarith [seven_le_logh nonneg below]) Nat.lt_two_pow_self.le
  obtain ⟨large, small⟩ := Blocks.hasMultipliers θ three (θ.card_eq.trans (pow_mul' ..)) m
  push_cast at large small
  rw [← pow_mul'] at large
  refine ⟨large, small.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ (ψ_pos below)).1 (le_two_pow_logh η)]

end LinearLength
