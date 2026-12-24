import Shared.LinearAlgebra.MeanValue

/-! # Taylor's theorem

The derivatives are given as a chain `f 0, f 1, f 2, …` in which each function is the derivative of the one before. When
they are known explicitly, this is easier to apply than Mathlib's form with `iteratedDerivWithin`. -/

open Set Nat

variable {a x M : ℝ}

/-- Taylor's theorem with Lagrange's remainder. -/
theorem taylor_lagrange (f : ℕ → ℝ → ℝ) (n : ℕ) (hf : ∀ k < n, ∀ t ∈ uIcc a x, HasDerivAt (f k) (f (k + 1) t) t) :
    ∃ c ∈ uIcc a x, f 0 x = ∑ k ∈ Finset.range n, f k a / k ! * (x - a) ^ k + f n c / n ! * (x - a) ^ n := by
  rcases n with _ | n
  · exact ⟨x, right_mem_uIcc, by simp⟩
  rcases eq_or_ne a x with rfl | ne
  · exact ⟨a, left_mem_uIcc, by simp [Finset.sum_range_succ']⟩
  have eq (k) (hk : k ≤ n + 1) : EqOn (iteratedDerivWithin k (f 0) (uIcc a x)) (f k) (uIcc a x) := by
    induction k with
    | zero => simp [EqOn]
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr (ih (by omega)) (ih (by omega) ht)]
      exact (hf k hk t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (inf_lt_sup.2 ne) t ht)
  have diff (k) (hk : k ≤ n) : DifferentiableOn ℝ (iteratedDerivWithin k (f 0) (uIcc a x)) (uIcc a x) :=
    .congr (fun t ht => (hf k (by omega) t ht).differentiableAt.differentiableWithinAt) (eq k (by omega))
  obtain ⟨c, hc, e⟩ := taylor_mean_remainder_lagrange (n := n) ne
    (contDiffOn_of_differentiableOn_deriv (n := n) fun k hk => diff k (mod_cast hk)) ((diff n le_rfl).mono Ioo_subset_Icc_self)
  refine ⟨c, Ioo_subset_Icc_self hc, ?_⟩
  rw [sub_eq_iff_eq_add'.1 e, eq _ le_rfl (Ioo_subset_Icc_self hc), taylor_within_apply, mul_div_right_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
  rw [eq k (Finset.mem_range.1 hk).le left_mem_uIcc, smul_eq_mul]
  ring

/-- The error of the Taylor polynomial, from a bound on the next derivative. -/
theorem abs_sub_taylor_le (f : ℕ → ℝ → ℝ) (n : ℕ) (hf : ∀ k < n, ∀ t ∈ uIcc a x, HasDerivAt (f k) (f (k + 1) t) t)
    (h : ∀ t ∈ uIcc a x, |f n t| ≤ M) :
    |f 0 x - ∑ k ∈ Finset.range n, f k a / k ! * (x - a) ^ k| ≤ M / n ! * |x - a| ^ n := by
  obtain ⟨c, hc, e⟩ := taylor_lagrange f n hf
  rw [e, add_sub_cancel_left, abs_mul, abs_div, abs_pow, abs_cast]
  gcongr
  exact h c hc

/-! ## The second order, on an interval `s` -/

variable {f f' f'' : ℝ → ℝ} {s : Set ℝ} [hs : s.OrdConnected]

theorem taylor_two (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (f'' t) t) (ha : a ∈ s) (hx : x ∈ s) :
    ∃ c ∈ s, f x = f a + f' a * (x - a) + f'' c / 2 * (x - a) ^ 2 := by
  obtain ⟨c, hc, e⟩ := taylor_lagrange (a := a) (x := x) (fun | 0 => f | 1 => f' | _ => f'') 2 fun
    | 0, _, t, ht => hf t (hs.uIcc_subset ha hx ht)
    | 1, _, t, ht => hf' t (hs.uIcc_subset ha hx ht)
  exact ⟨c, hs.uIcc_subset ha hx hc, by simpa [Finset.sum_range_succ] using e⟩

theorem le_taylor_two (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (f'' t) t)
    (h : ∀ t ∈ s, f'' t ≤ M) (ha : a ∈ s) (hx : x ∈ s) : f x ≤ f a + f' a * (x - a) + M / 2 * (x - a) ^ 2 := by
  obtain ⟨c, hc, e⟩ := taylor_two hf hf' ha hx
  rw [e]
  gcongr
  exact h c hc

theorem taylor_two_le (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (f'' t) t)
    (h : ∀ t ∈ s, M ≤ f'' t) (ha : a ∈ s) (hx : x ∈ s) : f a + f' a * (x - a) + M / 2 * (x - a) ^ 2 ≤ f x := by
  obtain ⟨c, hc, e⟩ := taylor_two hf hf' ha hx
  rw [e]
  gcongr
  exact h c hc

theorem abs_sub_tangent_le (hf : ∀ t ∈ s, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ s, HasDerivAt f' (f'' t) t)
    (h : ∀ t ∈ s, |f'' t| ≤ M) (ha : a ∈ s) (hx : x ∈ s) : |f x - f a - f' a * (x - a)| ≤ M / 2 * (x - a) ^ 2 := by
  have upper := le_taylor_two hf hf' (fun t ht => (abs_le.1 (h t ht)).2) ha hx
  have lower := taylor_two_le hf hf' (fun t ht => (abs_le.1 (h t ht)).1) ha hx
  exact abs_le.2 ⟨by linarith, by linarith⟩
