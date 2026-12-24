import Shared.Quantum.Operators

/-! # The potential behind Lemma 12.3

Let x₀ and x₁ be her true states with the two oracles, at some point of her circuit. Let φ be the state of an extractor that
passes this point on the way out, and χ its state on the way back. The potential, the paper's z, measures how far x₀ and x₁
are from φ, and how much of their difference lies along χ. The lemma consists of four facts about it.

* At the start it is zero, whatever χ is.
* It does not change while both oracles treat φ and χ alike.
* If φ and χ are moved, its square root grows by at most the length of the move.
* At the end, where χ is φ with the accepting states' sign changed, it bounds her advantage, without a square root. -/

noncomputable section
namespace OneWayToHiding
open Matrix Shared.Quantum
variable {ι : Type} [Fintype ι] (x₀ x₁ φ χ : Ket ι)

/-- The Cauchy–Schwarz inequality for two terms. -/
theorem sqrt_mul_add_sqrt_mul_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(a * x) + √(b * y) ≤ √((a + b) * (x + y)) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul (add_nonneg ha hb)]
  simpa using Real.sum_sqrt_mul_sqrt_le .univ (f := ![a, b]) (g := ![x, y]) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
    (Fin.forall_fin_two.2 ⟨hx, hy⟩)

def potential : ℝ := (normSq (x₀ - φ) + normSq (x₁ - φ)) / 2 + |(braket χ x₁).re - (braket χ x₀).re|

theorem potential_nonneg : 0 ≤ potential x₀ x₁ φ χ :=
  add_nonneg (div_nonneg (add_nonneg (normSq_nonneg _) (normSq_nonneg _)) two_pos.le) (abs_nonneg _)

@[simp] theorem potential_start : potential φ φ φ χ = 0 := by simp [potential]

theorem potential_step [DecidableEq ι] {V₀ V₁ : Op ι} (h₀ : IsUnitary V₀) (h₁ : IsUnitary V₁) {φ χ φ' χ' : Ket ι}
    (φ₀ : V₀ *ᵥ φ = φ') (φ₁ : V₁ *ᵥ φ = φ') (χ₀ : V₀ *ᵥ χ = χ') (χ₁ : V₁ *ᵥ χ = χ') :
    potential (V₀ *ᵥ x₀) (V₁ *ᵥ x₁) φ' χ' = potential x₀ x₁ φ χ := by
  rw [potential, potential, ← IsIsometry.normSq_mulVec h₀ (x₀ - φ), ← IsIsometry.normSq_mulVec h₁ (x₁ - φ),
    ← IsIsometry.braket_mulVec h₀ χ x₀, ← IsIsometry.braket_mulVec h₁ χ x₁, mulVec_sub, mulVec_sub, φ₀, φ₁, χ₀, χ₁]

omit [Fintype ι] in
theorem exists_mean_and_difference : ∃ m t : Ket ι, x₀ = m - t ∧ x₁ = m + t :=
  ⟨(2⁻¹ : ℂ) • (x₀ + x₁), (2⁻¹ : ℂ) • (x₁ - x₀), by module, by module⟩

/-- The potential in terms of the mean of her two states and half their difference. -/
theorem potential_eq (m t : Ket ι) : potential (m - t) (m + t) φ χ = ‖m - φ‖₂ ^ 2 + ‖t‖₂ ^ 2 + 2 * |(braket χ t).re| := by
  have : (braket χ (m + t)).re - (braket χ (m - t)).re = 2 * (braket χ t).re := by
    rw [braket_add_right, braket_sub_right, Complex.add_re, Complex.sub_re]; ring
  rw [potential, this, abs_mul, abs_two, sub_right_comm, add_sub_right_comm, normSq_sub (m - φ), normSq_add, norm₂_sq, norm₂_sq]
  ring

theorem abs_re_braket_le_add (χ' t : Ket ι) : |(braket χ' t).re| ≤ |(braket χ t).re| + ‖χ - χ'‖₂ * ‖t‖₂ := by
  have := (Complex.abs_re_le_norm _).trans (norm_braket_le (χ' - χ) t)
  rw [braket_sub_left, Complex.sub_re, norm₂_sub_comm] at this
  linarith [abs_sub_abs_le_abs_sub (braket χ' t).re (braket χ t).re]

theorem sqrt_potential_move (φ' χ' : Ket ι) :
    √(potential x₀ x₁ φ' χ') ≤ √(potential x₀ x₁ φ χ) + √(normSq (φ - φ') + normSq (χ - χ')) := by
  have nonneg := potential_nonneg x₀ x₁ φ χ
  obtain ⟨m, t, rfl, rfl⟩ := exists_mean_and_difference x₀ x₁
  have cross : ‖m - φ‖₂ * ‖φ - φ'‖₂ + ‖t‖₂ * ‖χ - χ'‖₂ ≤
      √(potential (m - t) (m + t) φ χ) * √(normSq (φ - φ') + normSq (χ - χ')) := by
    simp only [norm₂_eq_sqrt, ← Real.sqrt_mul (normSq_nonneg _), ← Real.sqrt_mul nonneg]
    refine (sqrt_mul_add_sqrt_mul_le (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (add_nonneg (normSq_nonneg _) (normSq_nonneg _))))
    rw [potential_eq, norm₂_sq, norm₂_sq]
    linarith [abs_nonneg (braket χ t).re]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt nonneg, Real.sq_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _))]
  have triangle := pow_le_pow_left₀ (norm₂_nonneg _) (norm₂_triangle m φ φ') 2
  linarith [potential_eq φ χ m t, potential_eq φ' χ' m t, abs_re_braket_le_add χ χ' t, norm₂_sq (φ - φ'),
    normSq_nonneg (χ - χ')]

section End
variable [DecidableEq ι] {R : Op ι} (unitary : IsUnitary R) (hermitian : Rᴴ = R)

/-- Her advantage, if `R` changes the sign of the states that she accepts. -/
def gapBetween (R : Op ι) (x₀ x₁ : Ket ι) : ℝ := |(braket (R *ᵥ x₁) x₁).re - (braket (R *ᵥ x₀) x₀).re| / 2

include unitary hermitian

theorem gapBetween_le (m t : Ket ι) :
    gapBetween R (m - t) (m + t) ≤ 2 * |(braket χ t).re| + 2 * (‖R *ᵥ φ - χ‖₂ + ‖m - φ‖₂) * ‖t‖₂ := by
  have symm : (braket (R *ᵥ t) m).re = (braket (R *ᵥ m) t).re := by rw [braket_mulVec_left, hermitian, re_braket_comm]
  have : (braket (R *ᵥ (m + t)) (m + t)).re - (braket (R *ᵥ (m - t)) (m - t)).re = 4 * (braket (R *ᵥ m) t).re := by
    simp only [mulVec_add, mulVec_sub, braket_add_left, braket_add_right, braket_sub_left, braket_sub_right, Complex.add_re,
      Complex.sub_re, symm]
    ring
  have near := abs_re_braket_le_add (R *ᵥ φ) (R *ᵥ m) t
  rw [← mulVec_sub, IsIsometry.norm₂_mulVec unitary, norm₂_sub_comm] at near
  rw [gapBetween, this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), norm₂_sub_comm]
  linarith [abs_re_braket_le_add χ (R *ᵥ φ) t]

theorem gapBetween_le_potential : gapBetween R x₀ x₁ ≤ potential x₀ x₁ φ (R *ᵥ φ) := by
  obtain ⟨m, t, rfl, rfl⟩ := exists_mean_and_difference x₀ x₁
  refine (gapBetween_le φ (R *ᵥ φ) unitary hermitian m t).trans ?_
  rw [potential_eq, sub_self, norm₂_zero]
  linarith [sq_nonneg (‖m - φ‖₂ - ‖t‖₂)]

/-- A last move of χ alone is a little cheaper than the others. This is what lowers the loss d + 1 to √(d (d + 1)). -/
theorem gapBetween_le_potential_add {d : ℝ} (hd : 0 < d) :
    gapBetween R x₀ x₁ ≤ √(d * (d + 1)) * (potential x₀ x₁ φ χ / d + normSq (R *ᵥ φ - χ)) := by
  obtain ⟨m, t, rfl, rfl⟩ := exists_mean_and_difference x₀ x₁
  refine (gapBetween_le φ χ unitary hermitian m t).trans ?_
  rw [potential_eq, ← norm₂_sq]
  have pos : 0 < √(d * (d + 1)) := Real.sqrt_pos.2 (by positivity)
  have sq : √(d * (d + 1)) ^ 2 = d * (d + 1) := Real.sq_sqrt (by positivity)
  have le : √(d * (d + 1)) ≤ d + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hd]⟩
  have means : 2 * √(d * (d + 1)) * ‖m - φ‖₂ * ‖t‖₂ ≤ (d + 1) * ‖m - φ‖₂ ^ 2 + d * ‖t‖₂ ^ 2 := by
    have := sq_nonneg (√(d + 1) * ‖m - φ‖₂ - √d * ‖t‖₂)
    rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity)] at this
    rw [Real.sqrt_mul hd.le]; linarith
  generalize √(d * (d + 1)) = D at *
  have expand (z B : ℝ) : D * (D * (z / d + B ^ 2)) = (d + 1) * z + (D * B) ^ 2 := by
    rw [← mul_assoc, ← pow_two, mul_pow, sq]; field_simp
  refine le_of_mul_le_mul_left ?_ pos
  rw [expand]
  linarith [sq_nonneg (‖t‖₂ - D * ‖R *ᵥ φ - χ‖₂), mul_le_mul_of_nonneg_right le (abs_nonneg (braket χ t).re)]

end End
end OneWayToHiding
