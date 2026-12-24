import BackdooredHashes.Information.Erasures

/-!
# A small bias costs only its square

The simulator replaces a bit with bias `t` by a uniform one at every position that it fixes. That should cost about
`t²`, and not `|t|`, because errors of random signs cancel. The paper gets this from the variance of a martingale (Lemma
8.5). We get it one step at a time, by comparing probabilities through a slightly convex function.
-/

noncomputable section
namespace BackdooredHashes

/-- A convex function on `[0, 1]` that fixes both ends and is close to the identity. -/
def bend (c p : ℝ) : ℝ := p - c * (p * (1 - p))

variable {c p : ℝ}

theorem bend_le_self (hc : 0 ≤ c) (h0 : 0 ≤ p) (h1 : p ≤ 1) : bend c p ≤ p :=
  sub_le_self _ (mul_nonneg hc (mul_nonneg h0 (sub_nonneg.2 h1)))

theorem le_bend_add (hc : 0 ≤ c) (p : ℝ) : p ≤ bend c p + c / 4 := by
  rw [bend]
  linarith [mul_nonneg hc (sq_nonneg (p - 1 / 2))]

/-- Jensen's inequality. -/
theorem bend_ex_le {α : Type} (hc : 0 ≤ c) (μ : Law α) (φ : α → ℝ) : bend c (μ.ex φ) ≤ μ.ex fun a => bend c (φ a) := by
  have expand (p) : bend c p = (1 - c) * p + c * p ^ 2 := by rw [bend]; ring
  simp only [expand, Law.ex_add, Law.ex_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (μ.ex_sq_le φ) hc)

/-- The slack in Jensen's inequality pays for tilting a fair coin by `t`, except for `t² / c`. -/
theorem bend_midpoint_le (hc : 0 < c) (hc1 : c ≤ 1) {p q : ℝ} (h0 : 0 ≤ p + q) (h2 : p + q ≤ 2) (t : ℝ) :
    bend c ((p + q) / 2) ≤ (1 + t) / 2 * bend c p + (1 - t) / 2 * bend c q + t ^ 2 / c := by
  obtain ⟨t, rfl⟩ : ∃ t', t = c * t' := ⟨t / c, by field_simp⟩
  have slope : (1 - c + c * (p + q)) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ (by linarith [mul_nonneg hc.le h0]) (by linarith [mul_le_mul_of_nonneg_left h2 hc.le]) 2
  rw [show (c * t) ^ 2 / c = c * t ^ 2 by field_simp]
  simp only [bend]
  linarith [mul_nonneg hc.le (sq_nonneg (p - q + t * (1 - c + c * (p + q)))),
    mul_le_mul_of_nonneg_left slope (mul_nonneg hc.le (sq_nonneg t))]

end BackdooredHashes
