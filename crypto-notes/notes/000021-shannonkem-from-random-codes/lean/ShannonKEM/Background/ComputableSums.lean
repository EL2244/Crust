import ShannonKEM.Background.TableEntries
/-! This file defines weighted sums whose terms depend on binomial coefficients and their partial
sums, in a form that Lean's kernel can evaluate with natural numbers and one final rational
division. The main result, `ws_eq`, shows that `ws` equals the corresponding sum of rationals when
`y` is positive. -/
noncomputable section
namespace ShannonKEM.Evaluation
open Counting
variable {α Ω : Type} {n m L : ℕ}
/-- The value `f n`. The kernel computes `n` first, and so only once, however often `f` uses it. -/
def force (n : ℕ) (f : ℕ → α) : α := n.casesOn (f 0) fun m => f m.succ
theorem force_eq (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
/-- The sum of the first `t` binomial coefficients. -/
def cum (m t : ℕ) : ℕ := ∑ j ∈ Finset.range t, m.choose j
/-- Take `k` steps along row `m` of Pascal's triangle and add up the values of `f`. The state is the
index `t`, the coefficient C(m, t), the sum of the earlier coefficients, and the total so far. -/
def scan (m : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  k.rec (fun _ _ _ a => a) fun _ go t c s a => force (s.add c) fun s => force (a.add (f t c s)) fun a =>
    force ((c.mul (m.sub t)).div t.succ) fun c => force t.succ fun t => go t c s a
/-- If the total so far has the first `t` terms, then the result has the first `t + k`. -/
theorem scan_eq (f : ℕ → ℕ → ℕ → ℕ) : ∀ k t a : ℕ, (a : ℚ) = ∑ j ∈ Finset.range t, (f j (Nat.choose m j) (cum m (j + 1)) : ℚ) →
    (scan m f k t (Nat.choose m t) (cum m t) a : ℚ) = ∑ j ∈ Finset.range (t + k), (f j (Nat.choose m j) (cum m (j + 1)) : ℚ)
  | 0, _, _, h => h
  | k + 1, t, a, h => by
    have e : ((Nat.choose m t).mul (m.sub t)).div t.succ = Nat.choose m (t + 1) := Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) (Nat.choose_succ_right_eq m t).symm
    have := scan_eq f k (t + 1) (a + f t (Nat.choose m t) (cum m (t + 1))) (by rw [Rat.natCast_add, h, Finset.sum_range_succ])
    rw [show t + (k + 1) = t + 1 + k by omega, ← this, ← e]
    simp only [scan, force_eq, cum, Finset.sum_range_succ]; rfl
/-- For positive `y`, this is the sum over `t < T` of `(x / y)^t * g t c s`, where `c` is the
binomial coefficient C(m, t) and `s` is the partial sum C(m, 0) + ... + C(m, t). -/
def ws (m x y T : ℕ) (g : ℕ → ℕ → ℕ → ℕ) : ℚ := (scan m (fun t c s => ((x.pow t).mul (y.pow (T.sub t))).mul (g t c s)) T 0 1 0 0 : ℕ) / (y ^ T : ℕ)
/-- The computation in natural numbers, over the common denominator `y ^ T`, gives the rational
sum. -/
theorem ws_eq {x y : ℕ} (hy : 0 < y) (T g) : ws m x y T g = ∑ t ∈ Finset.range T, ((x : ℚ) / y) ^ t * g t (Nat.choose m t) (cum m (t + 1)) := by
  have := scan_eq (m := m) (fun t c s => ((x.pow t).mul (y.pow (T.sub t))).mul (g t c s)) T 0 0 rfl
  have y0 : (0 : ℚ) < y := Rat.natCast_pos.2 hy
  rw [Nat.choose_zero_right, Nat.zero_add] at this
  rw [ws, show scan m _ T 0 1 0 0 = scan m _ T 0 1 (cum m 0) 0 from rfl, this, Finset.sum_div]
  refine sum_range_congr _ fun t h => ?_
  have e : (y : ℚ) ^ T = y ^ t * y ^ (T - t) := by rw [← pow_add, show t + (T - t) = T by omega]
  simp only [Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, Nat.cast_mul, Nat.cast_pow, e, div_pow]
  field_simp
/-- A binomial term, written with the ratio `r = u / v`, as the terms of `ws` are. -/
theorem pm_eq {u v r : ℚ} (h : r * v = u) (t : ℕ) : pm u v m t = v ^ m * (r ^ t * Nat.choose m t) := by
  by_cases q : m < t
  · rw [pm, Nat.choose_eq_zero_of_lt (n := m) (k := t) q]; simp
  · rw [pm, ← h, mul_pow, show v ^ m = v ^ t * v ^ (m - t) by rw [← pow_add, show t + (m - t) = m by omega]]; ring
end ShannonKEM.Evaluation
