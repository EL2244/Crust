import LargeCoefficients.SmallCoefficients
import LargeCoefficients.Optimality
import LargeCoefficients.Parameters
import LargeCoefficients.Background.Renaming
/-!
# The formula with the standard parameters

The three bounds on refutations are collected, for the formula `Ψ_w` of the standard game.
-/
noncomputable section
namespace LargeCoefficients
open ProofSystems CuttingPlanes Filter Game NumberCircuit
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- What Section 5 proves about `Ψ_w`. -/
structure Separates (w : ℕ) (Φ : CNF V) : Prop where
  width : Φ.WidthAtMost 4
  size : AboutTenthPower w Φ.length
  vars : Fintype.card V ≤ 180 * Φ.length
  /-- Proposition 5.5. -/
  short : ∃ lines, Refutation Φ lines ∧ NumbersBelow lines (2 ^ (5 * (standard w).k)) ∧ lines.length ≤ 10500 * Φ.length
  /-- Proposition 5.2. -/
  long : ∀ lines, SemanticRefutation Φ lines → CoefficientsBelow lines (2 ^ ((standard w).k / 3 : ℝ)) →
    2 ^ (w - 3) < lines.length
  /-- Section 2.6. -/
  tight : ∃ lines, Refutation Φ lines ∧ CoefficientsBelow lines 3 ∧ NumbersBelow lines (400 * Φ.length : ℕ) ∧
    lines.length ≤ (1500 * Φ.length) ^ (75 * (standard w).k)

theorem Separates.rename {w : ℕ} {Φ : CNF V} (h : Separates w Φ) (e : V ≃ W) : Separates w (rename e Φ) where
  width := widthAtMost_rename e h.width
  size := by simpa using h.size
  vars := by simpa [Fintype.card_congr e] using h.vars
  short := let ⟨_, valid, small, length⟩ := h.short; ⟨_, refutation_rename e valid, small.rename e, by simpa using length⟩
  long _ valid small := by
    simpa using h.long _ (rename_symm e (Φ := Φ) ▸ semanticRefutation_rename e.symm valid) (small.rename e.symm)
  tight := let ⟨_, valid, small, right, length⟩ := h.tight
    ⟨_, refutation_rename e valid, small.rename e, by simpa using right.rename e, by simpa using length⟩

/-- **Propositions 5.2 and 5.5,** and the remark of Section 2.6. (`L ≠ 0` holds for all `w ≥ 2`.) -/
theorem standard_separates : ∀ᶠ w in atTop, ∀ [NeZero (standard w).L], Separates w (standard w).formula := by
  filter_upwards [poly_le_two_pow 180 1, eventually_ge_atTop 160] with w poly large _
  have w_le_k : w ≤ (standard w).k := standard_w_le_k (by omega)
  have size := aboutTenthPower (w := w) (by omega) m_le_length (length_le w_le_k)
  have volume := ((standard w).volume_le w_le_k).trans (Nat.mul_le_mul_left 15 m_le_length)
  have vars : Fintype.card (standard w).Variable ≤ 180 * (standard w).formula.length := (card_var _).trans_le (by omega)
  have word := (standard w).K_le w_le_k
  refine ⟨width_formula, size, vars, ?short, fun lines valid small => ?long, ?tight⟩
  case short =>
    obtain ⟨lines, valid, length, small⟩ := (standard w).circuit.short_refutation ((standard w).k + 2) T_mem.1 T_mem.2
    have bits : (2 : ℤ) ^ (2 * (standard w).K + 11) ≤ 2 ^ (5 * (standard w).k) := pow_le_pow_right₀ one_le_two (by omega)
    refine ⟨lines, valid, ⟨fun I hI v => ?_, fun I hI => ?_⟩, by omega⟩
    · exact_mod_cast ((small I hI).1 v).trans_le bits
    · exact_mod_cast (small I hI).2.trans_le bits
  case long =>
    refine long_refutation (standard_admissible large) (B := 2 ^ (3 * (w * lg w))) ?_ valid fun I hI v => ?_
    · refine (Nat.cast_le.2 (Nat.succ_le_of_lt ?_)).trans (standard_le_R large)
      grw [vars, ← pow_one (180 * _), poly _ size, ← pow_add, standard_k]
      exact Nat.pow_lt_pow_right one_lt_two (by have := le_mul_lg (w := w) (by omega); omega)
    · have : (2 : ℝ) ^ ((standard w).k / 3 : ℝ) ≤ 2 ^ (3 * (w * lg w)) := by
        rw [← Real.rpow_natCast, standard_k]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ three_pos).2 (by norm_cast; omega))
      exact_mod_cast (small I hI v).le.trans this
  case tight =>
    obtain ⟨lines, valid, small, length⟩ := (standard w).circuit.exhaustive_refutation ((standard w).k + 2) T_mem.1 T_mem.2
    have := size.le
    have below {z : ℤ} (h : |z| ≤ 2 ∨ |z| ≤ 2 * Fintype.card (standard w).Variable + 1) :
        |(z : ℝ)| < (400 * (standard w).formula.length : ℕ) := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_lt]; omega
    refine ⟨lines, valid, fun I hI v => by exact_mod_cast ((small I hI).1 v).trans_lt (by omega : (2 : ℤ) < 3),
      ⟨fun I hI v => below (.inl ((small I hI).1 v)), fun I hI => below (.inr (small I hI).2)⟩, length.trans ?_⟩
    exact (Nat.pow_le_pow_left (by grw [vars]; omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

end LargeCoefficients
