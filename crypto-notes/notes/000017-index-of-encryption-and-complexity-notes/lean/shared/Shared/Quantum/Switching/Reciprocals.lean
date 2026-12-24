import Shared.Algebra.Polynomial.Lagrange
import Shared.LinearAlgebra.Sums

/-! # Polynomials that are bounded at the points 1/r

If a polynomial of degree `d` stays within 1 of its value at 0 at all the points 1/r, then at 1/r it is within O(d³/r) of that value.
The proof interpolates at `d` such points that are spaced like the squares. (Zhandry, *How to construct quantum random
functions*, 2012, Theorem B.1.) -/

noncomputable section
namespace Shared.Quantum
open Finset Polynomial

/-- For interpolation at the first `d` squares, each Lagrange coefficient at 0 is at most 2 in absolute value. -/
theorem prod_sq_div_abs_sub_le_two {d b : ℕ} (hb : b < d) :
    ∏ a ∈ (range d).erase b, ((a : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((b : ℝ) + 1) ^ 2| ≤ 2 := by
  obtain ⟨F, zero, succ, pos⟩ : ∃ F : ℕ → ℝ, F 0 = 1 ∧ (∀ n : ℕ, F (n + 1) = (n + 1) * F n) ∧ ∀ n, 0 < F n :=
    ⟨fun n => n.factorial, by simp, fun n => by simp [Nat.factorial_succ], fun n => Nat.cast_pos.2 n.factorial_pos⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ a : ℕ, ((a : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((b : ℝ) + 1) ^ 2| = w a := ⟨_, fun _ => rfl⟩
  have factor (a : ℕ) {c : ℝ} (hc : 0 < c) (h : (((a : ℝ) + 1) ^ 2 - ((b : ℝ) + 1) ^ 2) ^ 2 = c ^ 2) : w a * c = (a + 1) ^ 2 := by
    rw [← hw, (sq_eq_sq_iff_abs_eq_abs _ _).1 h, abs_of_pos hc, div_mul_cancel₀ _ hc.ne']
  simp only [hw]
  have below (n : ℕ) : ∀ l, b = n + l → (∏ a ∈ range n, w a) * (F b * F (b + 1 + n)) = F n ^ 2 * F l * F (b + 1) := by
    induction n with
    | zero => intro l h; obtain rfl : b = l := by omega
              simp [zero]
    | succ n ih =>
      intro l h
      have ih := ih (l + 1) (by omega)
      have wn := factor n (c := (l + 1) * (b + 1 + n + 1)) (by positivity) (by rw [h]; push_cast; ring)
      rw [succ l] at ih
      rw [prod_range_succ, ← add_assoc, succ (b + 1 + n), succ n]
      push_cast
      linear_combination w n * (b + 1 + n + 1) * ih + F n ^ 2 * F l * F (b + 1) * wn
  have all (m : ℕ) : (∏ a ∈ (range (b + 1 + m)).erase b, w a) * (F m * F (b + 1 + m + (b + 1))) = 2 * F (b + 1 + m) ^ 2 := by
    induction m with
    | zero =>
      have h := below b 0 rfl
      rw [show (range (b + 1 + 0)).erase b = range b by ext; simp; omega, add_zero, ← add_assoc, succ (b + 1 + b)]
      rw [zero, succ b] at *
      apply mul_left_cancel₀ (pos b).ne'
      push_cast
      linear_combination 2 * (b + 1) * h
    | succ m ih =>
      have wm := factor (b + 1 + m) (c := (m + 1) * (b + 1 + m + (b + 1) + 1)) (by positivity) (by push_cast; ring)
      rw [show (range (b + 1 + (m + 1))).erase b = insert (b + 1 + m) ((range (b + 1 + m)).erase b) by ext; simp; omega,
        prod_insert (by simp), show b + 1 + (m + 1) + (b + 1) = b + 1 + m + (b + 1) + 1 by omega, succ (b + 1 + m + (b + 1)),
        succ m, ← add_assoc (b + 1) m 1, succ (b + 1 + m)]
      push_cast at wm ⊢
      linear_combination w (b + 1 + m) * ((m + 1) * (b + 1 + m + (b + 1) + 1)) * ih + 2 * F (b + 1 + m) ^ 2 * wm
  have convex {m n : ℕ} (h : m ≤ n) (i : ℕ) : F (m + i) * F n ≤ F m * F (n + i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [← add_assoc, ← add_assoc, succ, succ, mul_assoc, mul_left_comm (F m)]
      exact mul_le_mul (by exact_mod_cast (by omega)) ih (mul_pos (pos _) (pos _)).le (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, d = b + 1 + m := ⟨d - (b + 1), by omega⟩
  have := convex (Nat.le_add_left m (b + 1)) (b + 1)
  rw [add_comm m] at this
  exact le_of_mul_le_mul_right ((all m).trans_le (by linarith)) (mul_pos (pos m) (pos (b + 1 + m + (b + 1))))

/-- Positive integers r₁, …, r_d for which i² rᵢ decreases and is at most the sum of the first `d` squares. -/
theorem exists_reciprocal_nodes (d : ℕ) : ∃ r : ℕ → ℕ, ∀ a < d, 0 < r a ∧ (a + 1) ^ 2 * r a ≤ ∑ j ∈ range d, (j + 1) ^ 2 ∧
    ∀ b, a < b → (b + 1) ^ 2 * r b ≤ (a + 1) ^ 2 * r a := by
  refine ⟨fun a => (∑ j ∈ Ico a d, (j + 1) ^ 2) / (a + 1) ^ 2, fun a ha => ?_⟩
  have first : ∑ j ∈ Ico a d, (j + 1) ^ 2 = (a + 1) ^ 2 + ∑ j ∈ Ico (a + 1) d, (j + 1) ^ 2 := sum_eq_sum_Ico_succ_bot ha _
  have pos : 0 < (a + 1) ^ 2 := by positivity
  refine ⟨Nat.div_pos (by omega) pos, (Nat.mul_div_le _ _).trans (sum_le_sum_of_subset fun j hj => ?_), fun b hb => ?_⟩
  · exact mem_range.2 (mem_Ico.1 hj).2
  · have later : ∑ j ∈ Ico b d, (j + 1) ^ 2 ≤ ∑ j ∈ Ico (a + 1) d, (j + 1) ^ 2 :=
      sum_le_sum_of_subset fun j hj => mem_Ico.2 ⟨le_trans hb (mem_Ico.1 hj).1, (mem_Ico.1 hj).2⟩
    have := Nat.lt_mul_div_succ (∑ j ∈ Ico a d, (j + 1) ^ 2) pos
    rw [Nat.mul_add, Nat.mul_one] at this
    exact (Nat.mul_div_le _ _).trans (by beta_reduce; omega)

theorem abs_eval_inv_sub_eval_zero_le {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d)
    (bounded : ∀ r : ℕ, 0 < r → |p.eval (r : ℝ)⁻¹ - p.eval 0| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |p.eval (n : ℝ)⁻¹ - p.eval 0| ≤ 2 / 3 * (d * (d + 1) * (2 * d + 1)) / n := by
  obtain ⟨r, hr⟩ := exists_reciprocal_nodes d
  have squares : 2 / 3 * ((d : ℝ) * (d + 1) * (2 * d + 1)) = 4 * (∑ j ∈ range d, (j + 1) ^ 2 : ℕ) := by
    clear hp hr
    induction d with
    | zero => simp
    | succ d ih => rw [sum_range_succ, Nat.cast_add (∑ _ ∈ _, _), mul_add 4, ← ih]; push_cast; ring
  rw [squares]
  generalize ∑ j ∈ range d, (j + 1) ^ 2 = T at hr
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rcases le_or_gt n T with small | large
  · exact (bounded n hn).trans ((one_le_div n_pos).2 (by exact_mod_cast (by omega)))
  have slope {m : ℕ} (hm : 0 < m) : |p.eval (m : ℝ)⁻¹ - p.eval 0| = |p.divX.eval (m : ℝ)⁻¹| / m := by
    have := congrArg (eval (m : ℝ)⁻¹) p.divX_mul_X_add
    rw [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at this
    rw [← this, add_sub_cancel_right, ← div_eq_mul_inv, abs_div, abs_of_pos (Nat.cast_pos.2 hm : (0 : ℝ) < m)]
  -- Nodes that are further apart than the squares have smaller Lagrange coefficients.
  have spread {x u v I J : ℝ} (hx : 0 < x) (hv : x ≤ v) (hJ : 0 < J) (h : I < J ∧ J * u ≤ I * v ∨ J < I ∧ I * v ≤ J * u) :
      |(x - v) / (u - v)| ≤ J / |J - I| := by
    have gap : 0 < |J - I| ∧ v * |J - I| ≤ J * |u - v| := by
      rcases h with ⟨lt, h⟩ | ⟨lt, h⟩
      · rw [abs_of_pos (sub_pos.2 lt)]
        exact ⟨sub_pos.2 lt, by linarith [mul_le_mul_of_nonneg_left (neg_le_abs (u - v)) hJ.le]⟩
      · rw [abs_of_neg (sub_neg.2 lt)]
        exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left (le_abs_self (u - v)) hJ.le]⟩
    have apart : 0 < |u - v| := pos_of_mul_pos_right ((mul_pos (hx.trans_le hv) gap.1).trans_le gap.2) hJ.le
    rw [abs_div, div_le_div_iff₀ apart gap.1, abs_of_nonpos (sub_nonpos.2 hv)]
    linarith [gap.2, mul_pos hx gap.1]
  have r_pos {a : ℕ} (ha : a < d) : (0 : ℝ) < r a := Nat.cast_pos.2 (hr a ha).1
  have ordered {a b : ℕ} (lt : a < b) (hb : b < d) : ((a : ℝ) + 1) ^ 2 < ((b : ℝ) + 1) ^ 2 ∧
      ((b : ℝ) + 1) ^ 2 * (r a : ℝ)⁻¹ ≤ ((a : ℝ) + 1) ^ 2 * (r b : ℝ)⁻¹ := by
    refine ⟨by exact_mod_cast Nat.pow_lt_pow_left (Nat.succ_lt_succ lt) two_ne_zero, ?_⟩
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (r_pos (lt.trans hb)) (r_pos hb)]
    exact_mod_cast (hr a (lt.trans hb)).2.2 b lt
  have distinct : Set.InjOn (fun a => (r a : ℝ)⁻¹) (range d) := by
    have ne {a b : ℕ} (hb : b < d) (e : (r a : ℝ)⁻¹ = (r b : ℝ)⁻¹) : ¬a < b := fun lt =>
      not_le.2 (mul_lt_mul_of_pos_right (ordered lt hb).1 (inv_pos.2 (r_pos hb))) (by simpa only [e] using (ordered lt hb).2)
    exact fun a ha b hb e => le_antisymm (not_lt.1 (ne (mem_range.1 ha) e.symm)) (not_lt.1 (ne (mem_range.1 hb) e))
  have degree : p.divX.degree < (range d).card := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [card_range] at hm; rw [coeff_divX]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  have term (b : ℕ) (hb : b ∈ range d) : |p.divX.eval (r b : ℝ)⁻¹ *
      ∏ a ∈ (range d).erase b, ((n : ℝ)⁻¹ - (r a : ℝ)⁻¹) / ((r b : ℝ)⁻¹ - (r a : ℝ)⁻¹)| ≤ T * (((b + 1 : ℕ) : ℝ) ^ 2)⁻¹ * 2 := by
    have hb := mem_range.1 hb
    rw [abs_mul, abs_prod]
    refine mul_le_mul ?_ (le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => ?_) (prod_sq_div_abs_sub_le_two hb))
      (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    · refine ((div_le_one (r_pos hb)).1 ((slope (hr b hb).1).ge.trans (bounded _ (hr b hb).1))).trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
      exact_mod_cast (hr b hb).2.1
    · have lt := mem_range.1 (mem_of_mem_erase ha)
      have le : r a ≤ n := ((Nat.le_mul_of_pos_left _ (by positivity)).trans (hr a lt).2.1).trans large.le
      exact spread (inv_pos.2 n_pos) (inv_anti₀ (r_pos lt) (Nat.cast_le.2 le)) (by positivity)
        ((lt_or_gt_of_ne (ne_of_mem_erase ha).symm).imp (ordered · lt) (ordered · hb))
  rw [slope hn, Lagrange.eval_eq_sum distinct degree]
  refine div_le_div_of_nonneg_right (((abs_sum_le_sum_abs _ _).trans (sum_le_sum term)).trans ?_) n_pos.le
  have zeta := Real.sum_inv_sq_le_two ((range d).image (· + 1))
  rw [sum_image fun _ _ _ _ h => Nat.succ_injective h] at zeta
  rw [← sum_mul, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left zeta (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]

end Shared.Quantum
