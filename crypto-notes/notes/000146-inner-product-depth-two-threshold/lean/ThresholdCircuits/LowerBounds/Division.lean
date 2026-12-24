import ThresholdCircuits.LowerBounds.Operator

/-!
# Dividing by using blocks

Taking the reciprocal of every entry may destroy low rank. But consider the block with the entries
`(ζ / f) ^ (j - i) / f`. It has rank 1, its diagonal is `1 / f`, the part below the diagonal is a polynomial in `f`, and
the part above is small when `ζ` is. So a quotient is nearly a polynomial plus a block of rank 1.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset Matrix

variable {n k e : ℕ} {S : Bits n → Bits n → Prop} {φ : Bits n → Bits n → ℝ} {ε : ℝ}

/-- On the set `S`, the function `φ` is within `ε` of a quotient of two matrices of rank at most `2 ^ e`. -/
def IsNearRatio (S : Bits n → Bits n → Prop) (φ : Bits n → Bits n → ℝ) (e : ℕ) (ε : ℝ) : Prop :=
  ∃ f₁ f₂ : Bits n → Bits n → ℝ, LowRank ℝ f₁ (2 ^ e) ∧ LowRank ℝ f₂ (2 ^ e) ∧
    ∀ x y, S x y → f₂ x y ≠ 0 ∧ |f₁ x y / f₂ x y - φ x y| ≤ ε

theorem IsNearRatio.mono {ε' : ℝ} : IsNearRatio S φ e ε → ε ≤ ε' → IsNearRatio S φ e ε'
  | ⟨f₁, f₂, h₁, h₂, near⟩, le => ⟨f₁, f₂, h₁, h₂, fun x y h => (near x y h).imp_right (·.trans le)⟩

theorem opNorm_le_of_entries {A : Matrix (Bits k) (Bits k) ℂ} {c : ℝ} (h : ∀ i j, ‖A i j‖ ≤ c) :
    A.opNorm ≤ 2 ^ k * c := by
  have : 0 ≤ c := (norm_nonneg _).trans (h default default)
  exact opNorm_le_of_row_col_sums (by positivity) (fun i => (sum_le_sum fun j _ => h i j).trans (by simp))
    fun j => (sum_le_sum fun i _ => h i j).trans (by simp)

/-- The division of one number by another. -/
theorem exists_division_polynomial (k : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) : ∃ C : ℕ → Matrix (Bits k) (Bits k) ℂ,
    ∀ a b : ℂ, b ≠ 0 → ‖ζ / b‖ ≤ 1 → ∃ E : Matrix (Bits k) (Bits k) ℂ, E.rank ≤ 1 ∧
      (a • ∑ d ∈ range (2 ^ k + 1), b ^ d • C d + E - (a / b) • 1).opNorm ≤ 2 ^ k * (‖a / b‖ * ‖ζ / b‖) := by
  have place : Bits k ≃ Fin (2 ^ k) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun d => .of fun i j => if (place i : ℕ) = place j + d + 1 then -(ζ ^ (d + 1))⁻¹ else 0, fun a b hb small =>
    ⟨vecMulVec (fun i => a / b / (ζ / b) ^ (place i : ℕ)) fun j => (ζ / b) ^ (place j : ℕ), rank_vecMulVec_le _ _,
      opNorm_le_of_entries fun i j => ?_⟩⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, of_apply, vecMulVec_apply,
    smul_eq_mul, Matrix.one_apply, ← place.injective.eq_iff (a := i), Fin.ext_iff]
  have lt := (place i).2
  obtain ⟨w, rfl⟩ : ∃ w, ζ = w * b := ⟨ζ / b, (div_mul_cancel₀ _ hb).symm⟩
  have hw := left_ne_zero_of_mul hζ
  rw [mul_div_cancel_right₀ _ hb] at small ⊢
  generalize (place i : ℕ) = i at lt
  generalize (place j : ℕ) = j
  have zero {z : ℂ} (h : z = 0) : ‖z‖ ≤ ‖a / b‖ * ‖w‖ := by rw [h, norm_zero]; positivity
  obtain h | rfl | h := lt_trichotomy j i
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [sum_eq_single_of_mem d (mem_range.2 (by omega)) fun _ _ _ => by rw [ite_eq_right (by omega), mul_zero], ite_eq_left rfl,
      ite_eq_right (by omega), mul_pow]
    exact zero (by field_simp; ring)
  · rw [sum_eq_zero fun _ _ => by rw [ite_eq_right (by omega), mul_zero], ite_eq_left rfl]
    exact zero (by field_simp; ring)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [sum_eq_zero fun _ _ => by rw [ite_eq_right (by omega), mul_zero], ite_eq_right (by omega),
      show a * 0 + a / b / w ^ i * w ^ (i + d + 1) - a / b * 0 = a / b * w ^ (d + 1) by field_simp; ring,
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) small d.succ_ne_zero) (norm_nonneg _)

/-- A division with blocks of size `2 ^ k` raises the logarithm of the rank from `e` to this number. -/
def divisionCost (k e : ℕ) : ℕ := e + (e + 1) * 2 ^ k

/-- **A quotient of two matrices of low rank is nearly a matrix of low rank plus blocks of rank 1.** -/
theorem IsNearRatio.divide (h : IsNearRatio S φ e ε) (hε : 0 < ε) (k : ℕ) :
    ∃ L : Blocks n k, LowRank ℂ L (2 ^ divisionCost k e) ∧ ∀ x y, S x y →
      ∃ E : Matrix (Bits k) (Bits k) ℂ, E.rank ≤ 1 ∧ (L x y + E - (φ x y : ℂ) • 1).opNorm ≤ 2 * ε := by
  obtain ⟨f₁, f₂, h₁, h₂, near⟩ := h
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Bits n × Bits n => max 1 (max (1 / ‖(f₂ p.1 p.2 : ℂ)‖)
    (2 ^ k * (‖(f₁ p.1 p.2 : ℂ) / f₂ p.1 p.2‖ * (1 / ‖(f₂ p.1 p.2 : ℂ)‖)) / ε))
  simp only [max_le_iff] at hK
  have pos : 0 < K := one_pos.trans_le (hK default).1
  obtain ⟨C, hC⟩ := exists_division_polynomial k (inv_ne_zero (Complex.ofReal_ne_zero.2 pos.ne'))
  refine ⟨fun x y => (f₁ x y : ℂ) • ∑ d ∈ range (2 ^ k + 1), (f₂ x y : ℂ) ^ d • C d,
    ((h₁.map Complex.ofRealHom).smul ((h₂.map Complex.ofRealHom).polynomial (2 ^ k) C)).mono ?_, fun x y hS => ?_⟩
  · rw [divisionCost, pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_lt_pow_succ one_lt_two) _)
  obtain ⟨nonzero, near⟩ := near x y hS
  have norm : ‖(K : ℂ)⁻¹ / f₂ x y‖ = 1 / ‖(f₂ x y : ℂ)‖ / K := by
    rw [norm_div, norm_inv, Complex.norm_real K, Real.norm_of_nonneg pos.le]; ring
  obtain ⟨E, rank, small⟩ := hC (f₁ x y) (f₂ x y) (Complex.ofReal_ne_zero.2 nonzero)
    (norm.trans_le ((div_le_one pos).2 (hK (x, y)).2.1))
  refine ⟨E, rank, (opNorm_sub_le_add_sub _ _ _).trans ((add_le_add (small.trans ?_) ?_).trans_eq (two_mul ε).symm)⟩
  · rw [norm, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ pos, mul_comm ε]
    exact (div_le_iff₀ hε).1 (hK (x, y)).2.2
  · rwa [← sub_smul, opNorm_smul, opNorm_one, mul_one, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real]

end ThresholdCircuits.LowerBounds
