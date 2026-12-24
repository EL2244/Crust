import ShannonKEM.Quantum.Near
/-!
# A linear form of the Hellinger distance

The least value of `p a + q / a` is `2 √(p q)`. So a lower bound for all `a` says that `p` and `q` are
close on the scale of square roots, and being linear in `p` and `q`, it survives any averaging. Asking
for it only when `a ≥ 1/2` costs a factor of two.
-/
namespace ShannonKEM.KEM

/-- Coins with the biases `p` and `q` have a squared Hellinger distance of at most about `ε`. -/
def Similar (ε p q : ℝ) : Prop :=
  ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → 2 ≤ (b + (a - b) * p) + (b⁻¹ + (a⁻¹ - b⁻¹) * q) + ε

namespace Similar
variable {ε ε' p q : ℝ} {α : Type*}

theorem mono (h : Similar ε p q) (le : ε ≤ ε') : Similar ε' p q :=
  fun a b ha hb => by linarith [h a b ha hb]

theorem ex (μ : Law α) {ε p q : α → ℝ} (h : ∀ x, Similar (ε x) (p x) (q x)) :
    Similar (μ.ex ε) (μ.ex p) (μ.ex q) := fun a b ha hb => by
  simpa only [μ.ex_add, μ.ex_const_mul, μ.ex_const] using μ.const_le_ex fun x => h x a b ha hb

theorem of_probabilities (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) : Similar 2 p q :=
  fun a b ha hb => by
    have a0 : 0 ≤ a := by linarith
    have b0 : 0 ≤ b := by linarith
    linarith [mul_nonneg a0 hp, mul_nonneg b0 (sub_nonneg.2 hp'), mul_nonneg (inv_nonneg.2 a0) hq,
      mul_nonneg (inv_nonneg.2 b0) (sub_nonneg.2 hq')]

/-- An event that is impossible on one side is rare on the other. -/
theorem le_of_zero (h : Similar ε p 0) : p ≤ 2 * ε := by
  have := h (1 / 2) 1 le_rfl (by norm_num)
  rw [inv_one] at this
  linarith

private theorem best {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ a : ℝ, 1 / 2 ≤ a ∧ a * u ^ 2 + a⁻¹ * v ^ 2 ≤ u ^ 2 + v ^ 2 - (u - v) ^ 2 / 2 := by
  rcases hu.eq_or_lt with rfl | pos
  · exact ⟨2, by norm_num, by linarith⟩
  rcases le_or_gt v (u / 2) with small | large
  · exact ⟨1 / 2, le_rfl, by norm_num; nlinarith⟩
  have : 0 < v := by linarith
  refine ⟨v / u, (le_div_iff₀ pos).2 (by linarith), ?_⟩
  rw [show v / u * u ^ 2 + (v / u)⁻¹ * v ^ 2 = 2 * u * v by field_simp; ring]
  linarith [sq_nonneg (u - v)]

theorem near (h : Similar ε p q) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Near √(2 * ε) p q := by
  obtain ⟨a, ha, yes⟩ := best (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)
  obtain ⟨b, hb, no⟩ := best (Real.sqrt_nonneg (1 - p)) (Real.sqrt_nonneg (1 - q))
  have p1 := Real.sq_sqrt hp
  have q1 := Real.sq_sqrt hq
  have p0 := Real.sq_sqrt (sub_nonneg.2 hp')
  have q0 := Real.sq_sqrt (sub_nonneg.2 hq')
  rw [p1, q1] at yes
  rw [p0, q0] at no
  have hellinger : (√p - √q) ^ 2 + (√(1 - p) - √(1 - q)) ^ 2 ≤ 2 * ε := by linarith [h a b ha hb]
  refine ⟨Real.abs_le_sqrt (le_trans ?_ hellinger),
    Real.abs_le_sqrt (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hellinger)⟩
  clear yes no hellinger
  generalize √(1 - p) = u' at *
  generalize √(1 - q) = v' at *
  generalize √p = u at *
  generalize √q = v at *
  -- With p = sin² α and q = sin² β, we have p - q = sin (α - β) sin (α + β).
  have hu : u ^ 2 + u' ^ 2 = 1 := by linarith
  have hv : v ^ 2 + v' ^ 2 = 1 := by linarith
  have one : (u ^ 2 + u' ^ 2) * (v ^ 2 + v' ^ 2) = 1 := by rw [hu, hv, one_mul]
  have sum : (u * v' + u' * v) ^ 2 ≤ 1 := by linarith [sq_nonneg (u * v - u' * v')]
  have : p - q = (u * v' - u' * v) * (u * v' + u' * v) := by
    rw [← p1, ← q1]
    linear_combination v ^ 2 * hu - u ^ 2 * hv
  rw [this, mul_pow]
  refine (mul_le_of_le_one_right (sq_nonneg _) sum).trans ?_
  linarith [sq_nonneg (1 - (u * v + u' * v'))]

end Similar
end ShannonKEM.KEM
