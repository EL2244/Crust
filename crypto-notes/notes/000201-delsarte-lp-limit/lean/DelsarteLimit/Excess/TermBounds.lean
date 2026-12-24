import DelsarteLimit.Excess.Margin

/-! # The size of a folded term, and its sign near the real axis

A folded term is at most a constant times the monomial by which it is measured. Near the real axis it *is* that
monomial, times an amplitude whose sign we know. These are the signs listed in Step 4 of Proposition 10.4. -/

open Set Real

namespace DelsarteLimit.Sheet

variable {U : Sheet} {a s x y : ℝ} {q : ℂ} {N j : ℕ} {ψ : ℂ → ℂ}

theorem pow_mul_pow_eq_exp {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hN : 0 < N) (hj : j ≤ N) :
    u ^ (N - j) * v ^ j = exp (N * ((1 - j / N) * log u + j / N * log v)) := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [← rpow_natCast, ← rpow_natCast, rpow_def_of_pos hu, rpow_def_of_pos hv, ← exp_add, Nat.cast_sub hj]
  congr 1
  field_simp

namespace Tame

variable (h : U.Tame a q) (e : Edge)
include h

/-- A heavier monomial is smaller. -/
theorem height_anti (hxy : x ≤ y) : U.height e y q ≤ U.height e x q := by
  have := log_le_log (h.pos e) (h.le e)
  unfold height
  nlinarith

theorem norm_monomial (hN : 0 < N) (hj : j ≤ N) : ‖U.monomial e N j q‖ = exp (N * U.height e (j / N) q) := by
  rw [monomial, norm_mul, norm_pow, norm_pow, pow_mul_pow_eq_exp ((h.pos e).trans_le (h.le e)) (h.pos e) hN hj, height]

theorem height_le_order (hN : 0 < N) : U.height e (j / N) q ≤ U.height e (e.order N j) q :=
  h.height_anti e (by rcases e.order_cases hN j with ⟨-, _, _⟩ | ⟨-, _, ⟨-, _⟩ | ⟨-, _⟩⟩ <;> linarith)

/-- The left half of a term is at most the monomial by which the term is measured. -/
theorem norm_mirror_le (hN : 0 < N) (hj : j ≤ N) : ‖U.mirror N j q e‖ ≤ exp (N * U.height e (e.order N j) q) := by
  have pos := (h.pos e).trans_le (h.le e)
  cases e <;> simp only [mirror, norm_mul, norm_pow, norm_neg]
  · rw [pow_mul_pow_eq_exp pos (h.pos _) hN hj]
    gcongr
    exact h.height_le_order .inner hN
  · rw [pow_mul_pow_eq_exp (h.pos _) pos hN hj]
    gcongr
    refine le_of_eq_of_le (by rw [height]; ring) (h.height_anti .outer (y := 1 - j / N) ?_)
    rcases Edge.outer.order_cases hN j with ⟨-, _, _⟩ | ⟨-, _, ⟨-, _⟩ | ⟨⟨⟩, _⟩⟩ <;> linarith

theorem norm_right_le (ha : 0 < a) (N : ℕ) (s : ℝ) : ‖U.right (U.twist N s) q‖ ≤ a⁻¹ / 2 := by
  have := h.bounded _ (U.twist_mem N s)
  rw [← le_div_iff₀' ha] at this
  exact this.trans_eq (by ring)

theorem norm_left_le (ha : 0 < a) (N : ℕ) (s : ℝ) : ‖U.left (U.twist N s) q‖ ≤ a⁻¹ / 2 := by
  refine le_trans ?_ (h.norm_right_le ha N s)
  rw [left, right, norm_mul, norm_mul]
  gcongr
  exact h.le _

/-- A folded term is small if both its halves are. -/
theorem norm_term_le (ha : 0 < a) (hs : |s| = 1) (hN : 0 < N) (hj : j ≤ N) {m : ℝ}
    (hr : (ψ q).re + U.height e (j / N) q ≤ m) (hl : -(ψ q).re + U.height e (e.order N j) q ≤ m) :
    ‖U.term N s ψ e j q‖ ≤ a⁻¹ * exp (N * m) := by
  have r : ‖Complex.exp (N * ψ q)‖ * ‖U.monomial e N j q‖ ≤ exp (N * m) := by
    rw [h.norm_monomial e hN hj, Complex.norm_exp, ← exp_add, exp_le_exp]
    simpa [mul_add] using mul_le_mul_of_nonneg_left hr N.cast_nonneg
  have l : ‖Complex.exp (-(N * ψ q))‖ * ‖U.mirror N j q e‖ ≤ exp (N * m) := by
    refine (mul_le_mul_of_nonneg_left (h.norm_mirror_le e hN hj) (norm_nonneg _)).trans ?_
    rw [Complex.norm_exp, ← exp_add, exp_le_exp]
    simpa [mul_add] using mul_le_mul_of_nonneg_left hl N.cast_nonneg
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, norm_eq_abs, hs]
  linarith [mul_le_mul (h.norm_right_le ha N s) r (by positivity) (by positivity),
    mul_le_mul (h.norm_left_le ha N s) l (by positivity) (by positivity)]

/-- One bound that serves for both halves. -/
theorem norm_term_le_of_abs (ha : 0 < a) (hs : |s| = 1) (hN : 0 < N) (hj : j ≤ N) {m : ℝ}
    (hm : |(ψ q).re| + U.height e (e.order N j) q ≤ m) : ‖U.term N s ψ e j q‖ ≤ a⁻¹ * exp (N * m) :=
  h.norm_term_le e ha hs hN hj (by linarith [le_abs_self (ψ q).re, h.height_le_order (j := j) e hN])
    (by linarith [neg_le_abs (ψ q).re])

end Tame

/-- `w` is `v` times a bounded amplitude whose real part is at least `a`. -/
def Along (a : ℝ) (w v : ℂ) : Prop := ∃ amp : ℂ, w = amp * v ∧ a ≤ amp.re ∧ ‖amp‖ ≤ a⁻¹

/-- An amplitude may consist of a main part and a smaller remainder. -/
theorem along_add {w v main rest : ℂ} (eq : w = (main + rest) * v) (h : a + ‖rest‖ ≤ main.re) (ha : 0 < a)
    (bound : ‖main‖ ≤ a⁻¹ / 2) : Along a w v :=
  ⟨_, eq, by rw [Complex.add_re]; linarith [(abs_le.1 (Complex.abs_re_le_norm rest)).1],
    by linarith [norm_add_le main rest, Complex.re_le_norm main]⟩

namespace NearlyReal

variable (h : U.NearlyReal a q)
include h

/-- Up to the middle weight, the right half of a term decides its sign. -/
theorem along_light (e : Edge) (ha : 0 < a) (hs : |s| = 1) (hN : 0 < N) (hj : 2 * j ≤ N) (hψ : 0 ≤ (ψ q).re) :
    Along a (U.term N s ψ e j q) (Complex.exp (N * ψ q) * U.monomial e N j q) := by
  have norm := h.norm_monomial e hN (show j ≤ N by omega)
  have ne : U.monomial e N j q ≠ 0 := norm_pos_iff.1 (norm ▸ exp_pos _)
  have ne' := Complex.exp_ne_zero (N * ψ q)
  refine along_add (rest := s * U.left (U.twist N s) q *
    (Complex.exp (-(N * ψ q)) * U.mirror N j q e / (Complex.exp (N * ψ q) * U.monomial e N j q)))
    (by rw [term]; field_simp) (le_trans ?_ (h.right _ (U.twist_mem N s))) ha (h.norm_right_le ha N s)
  simp only [norm_mul, norm_div, Complex.norm_real, norm_eq_abs, hs, one_mul, add_le_add_iff_left]
  refine mul_le_of_le_one_right (norm_nonneg _)
    (div_le_one_of_le₀ (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)) (by positivity))
  · simpa [Complex.norm_exp] using mul_nonneg N.cast_nonneg hψ
  · simpa only [norm, e.order_of_le hj] using h.norm_mirror_le e hN (show j ≤ N by omega)

/-- The left half of a heavy term decides its sign, which is therefore `s`. -/
theorem along_heavy (ha : 0 < a) (hs : |s| = 1) (hj : j ≤ N) (heavy : N + 2 ≤ 2 * j) :
    Along a (s * U.term N s (fun _ => 0) .outer j q) (U.monomial .outer N (N - j) q) := by
  have pos := (h.pos .outer).trans_le (h.le _)
  have ne := norm_pos_iff.1 pos
  have square : (s : ℂ) * s = 1 := by exact_mod_cast show s * s = 1 by rw [← abs_mul_abs_self, hs, one_mul]
  -- The right half is the left half times a positive power of `z`.
  obtain ⟨i, n, rfl, rfl⟩ : ∃ i n, j = i + n + 2 ∧ N = i + (i + n + 2) := ⟨N - j, 2 * j - N - 2, by omega, by omega⟩
  generalize hν : U.twist (i + (i + n + 2)) s = ν
  obtain ⟨z, hz⟩ : ∃ z, U.P₁ .outer q = z * U.P₀ .outer q := ⟨_, (div_mul_cancel₀ _ ne).symm⟩
  have norm : ‖U.P₁ .outer q‖ / ‖U.P₀ .outer q‖ = ‖z‖ := by rw [hz, norm_mul, mul_div_cancel_right₀ _ pos.ne']
  refine along_add (main := U.left ν q) (rest := s * U.left ν q * z * z ^ n) ?_
    (le_trans ?_ (h.left ν (hν ▸ U.twist_mem _ s))) ha (hν ▸ h.norm_left_le ha _ s)
  · simp only [term, hν, monomial, mirror, Sheet.left, Sheet.right, hz, Nat.add_sub_cancel, Nat.add_sub_cancel_left,
      mul_zero, neg_zero, Complex.exp_zero]
    linear_combination Complex.exp (ν * U.turn q) * z ^ (i + 1) * U.P₀ .outer q ^ (2 * i + n + 3) * square
  · simp only [norm, norm_mul, norm_pow, Complex.norm_real, norm_eq_abs, hs, one_mul, add_le_add_iff_left]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (norm ▸ (div_le_one pos).2 (h.le _)))

end NearlyReal

/-- Without a multiplier, a term away from the middle weight has the sign `1` if it is light and `s` if it is heavy. -/
theorem exists_along (e : Edge) (ha : 0 < a) (hs : |s| = 1) (hN : 0 < N) (hj : j ≤ N)
    (h : 2 ≤ N * (1 - 2 * e.order N j)) :
    ∃ i ≤ N, e.order N j = i / N ∧ ∀ q, U.NearlyReal a q →
      Along a ((if 2 * j ≤ N then 1 else s : ℝ) * U.term N s (fun _ => 0) e j q) (U.monomial e N i q) := by
  have : (N : ℝ) ≠ 0 := by positivity
  rcases e.order_cases hN j with ⟨le, -, eq⟩ | ⟨lt, -, ⟨rfl, eq⟩ | ⟨-, eq⟩⟩
  · exact ⟨j, hj, eq, fun q hq => by simpa [le] using hq.along_light (ψ := fun _ => 0) e ha hs hN le le_rfl⟩
  · refine ⟨N - j, by omega, by rw [eq, Nat.cast_sub hj]; field_simp, fun q hq => ?_⟩
    rw [ite_eq_right (not_le.2 lt)]
    rw [eq, show N * (1 - 2 * (1 - j / N : ℝ)) = 2 * j - N by field_simp; ring] at h
    exact hq.along_heavy ha hs hj (by exact_mod_cast show (N + 2 : ℝ) ≤ 2 * j by linarith)
  · rw [eq] at h; linarith

/-- A folded term satisfies the hypothesis of the contour estimates. -/
theorem Margin.dominated (h : U.Margin a) (e : Edge) (hs : |s| = 1) (hN : 0 < N) (hj : j ≤ N) :
    U.Dominated e (e.order N j) N (a⁻¹ * exp (N * U.level e (e.order N j)))
      (U.term N s (fun _ => 0) e j) := fun q hq => by
  rw [mul_assoc, ← exp_add, ← mul_add]
  exact (h.tame q hq).norm_term_le_of_abs e h.pos hs hN hj (by simp)

end DelsarteLimit.Sheet
