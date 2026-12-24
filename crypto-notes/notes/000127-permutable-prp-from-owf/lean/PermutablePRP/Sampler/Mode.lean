import PermutablePRP.Sampler.Rejection
import PermutablePRP.Tables.Hypergeometric

/-!
# The hypergeometric distribution is unimodal

The ratio of two consecutive probabilities crosses 1 at a point that has a closed form, so no search for the mode is needed.
-/

noncomputable section
namespace PermutablePRP.Sampling

variable {m : Margins}

/-- Moving two dots from one diagonal of a table to the other. -/
theorem probability_diagonal (a b c d : ℕ) : Table.probability ⟨a + 1, b, c, d + 1⟩ * ((a + 1) * (d + 1)) =
    Table.probability ⟨a, b + 1, c + 1, d⟩ * ((b + 1) * (c + 1)) := by
  have same : Table.margins ⟨a + 1, b, c, d + 1⟩ = Table.margins ⟨a, b + 1, c + 1, d⟩ := by
    ext <;> simp only [Table.margins] <;> omega
  simp only [Table.probability, same, Nat.factorial_succ]
  push_cast
  field_simp

/-- The ratio of two consecutive probabilities. -/
theorem mass_corner_succ (h : m.Balanced) (z : ℕ) :
    (corner m).mass (z + 1) * ((z + 1) * (m.s₁ + z + 1 - m.r₀)) = (corner m).mass z * ((m.r₀ - z) * (m.s₀ - z)) := by
  rw [mass_corner h, mass_corner h]
  split_ifs with next fits fits
  · obtain ⟨b, c, d, hb, hc, hd⟩ : ∃ b c d, m.r₀ = z + b + 1 ∧ m.s₀ = z + c + 1 ∧ m.s₁ = b + d + 1 :=
      ⟨m.r₀ - z - 1, m.s₀ - z - 1, m.s₁ + z - m.r₀, by omega⟩
    rw [show m.table (z + 1) = ⟨z + 1, b, c, d + 1⟩ by ext <;> simp only [Margins.table] <;> omega,
      show m.table z = ⟨z, b + 1, c + 1, d⟩ by ext <;> simp only [Margins.table] <;> omega, hb, hc, hd]
    push_cast
    linear_combination probability_diagonal z b c d
  · simp [show m.r₀ = m.s₁ + z + 1 by omega]
  · rcases (by omega : m.r₀ = z ∨ m.s₀ = z) with eq | eq <;> simp [eq]
  · simp

/-- A most likely value of the top left entry. -/
def mode (m : Margins) : ℕ := (m.r₀ + 1) * (m.s₀ + 1) / (m.s₀ + m.s₁ + 2)

theorem mode_le (m : Margins) : mode m ≤ m.r₀ :=
  Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mul_lt_mul_of_pos_left (by omega) m.r₀.succ_pos))

theorem unimodal_corner (h : m.Balanced) : Unimodal (corner m) (mode m) := by
  have below (z : ℕ) : z < mode m ↔ ((z + 1) * (m.s₁ + z + 1 - m.r₀) : ℝ) ≤ (m.r₀ - z) * (m.s₀ - z) := by
    rw [mode, ← Nat.add_one_le_iff, Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro _ <;> linarith
  have positive {z : ℕ} (le : m.r₀ ≤ m.s₁ + z) : (0 : ℝ) < (z + 1) * (m.s₁ + z + 1 - m.r₀) :=
    mul_pos (by positivity) (sub_pos.2 (by exact_mod_cast Nat.lt_succ_of_le le))
  refine ⟨monotoneOn_of_le_add_one Set.ordConnected_Iic fun z _ _ hz => ?_, antitoneOn_nat_Ici_of_succ_le fun z hz => ?_⟩
  · by_cases fits : Fits m z
    · refine le_of_mul_le_mul_right ?_ (positive fits.2.2)
      rw [mass_corner_succ h]
      exact mul_le_mul_of_nonneg_left ((below z).1 hz) (Law.mass_nonneg _ _)
    · rw [mass_corner h z, ite_eq_right fits]
      exact Law.mass_nonneg _ _
  · by_cases fits : Fits m (z + 1)
    · refine le_of_mul_le_mul_right ?_ (mul_pos (sub_pos.2 (Nat.cast_lt.2 fits.1)) (sub_pos.2 (Nat.cast_lt.2 fits.2.1)))
      rw [← mass_corner_succ h]
      exact mul_le_mul_of_nonneg_left (not_le.1 (mt (below z).2 (not_lt.2 hz))).le (Law.mass_nonneg _ _)
    · rw [mass_corner h (z + 1), ite_eq_right fits]
      exact Law.mass_nonneg _ _

end PermutablePRP.Sampling
