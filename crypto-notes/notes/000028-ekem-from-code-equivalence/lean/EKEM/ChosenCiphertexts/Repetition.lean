import EKEM.ChosenCiphertexts.Runs

/-! # Repeated runs

Running the attacker `m` times on the same keys makes an interruption up to `m` times as likely, which pays for
generating the keys. -/

noncomputable section
namespace EKEM
open Finset

variable (m : ℕ) {η : ℝ}

theorem atLeastOnce_mem (h : η ∈ Set.Icc (0 : ℝ) 1) : atLeastOnce m η ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 h.2) (sub_le_self _ h.1)), sub_le_self _ (pow_nonneg (sub_nonneg.2 h.2) _)⟩

/-- Split according to the first run that is interrupted. -/
theorem atLeastOnce_eq (η : ℝ) : atLeastOnce m η = ∑ j ∈ range m, η * (1 - η) ^ j := by
  induction m with
  | zero => simp [atLeastOnce]
  | succ m ih => rw [sum_range_succ, ← ih, atLeastOnce, atLeastOnce]; ring

theorem atLeastOnce_le (h : η ∈ Set.Icc (0 : ℝ) 1) : atLeastOnce m η ≤ m * η := by
  have := one_add_mul_le_pow (a := -η) (by linarith [h.2]) m
  rw [atLeastOnce, sub_eq_add_neg 1 η]
  linarith

theorem atLeastOnce_le_sum {ι : Type} [Fintype ι] {ηs : ι → ℝ} (h : η ∈ Set.Icc (0 : ℝ) 1)
    (part : ∀ i, ηs i ∈ Set.Icc 0 η)
    (cover : η ≤ ∑ i, ηs i) : atLeastOnce m η ≤ ∑ i, atLeastOnce m (ηs i) := by
  have nonneg := sub_nonneg.2 h.2
  simp only [atLeastOnce_eq]
  rw [sum_comm]
  refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right cover (pow_nonneg nonneg j)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg (sub_le_sub_left (part i).2 1) j) (part i).1

/-- The bound of one-way to hiding in terms of `m` runs. With `u = (1 - η) ^ (m - 1)` we take `u` parts of that bound
and `1 - u` parts of the bound 1. -/
theorem le_of_repeated {m : ℕ} (hm : 1 ≤ m) {l q x : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (h : η ∈ Set.Icc (0 : ℝ) 1)
    (le_one : x ≤ 1)
    (bound : ∀ l > 0, x ≤ η + q * l + η / l) : x ≤ q * l + (1 + 1 / (m * l)) * atLeastOnce m η := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have nonneg := sub_nonneg.2 h.2
  have exactly : (m + 1 : ℕ) * (η * (1 - η) ^ m) ≤ atLeastOnce (m + 1) η := by
    rw [atLeastOnce_eq]
    simpa using card_nsmul_le_sum (range (m + 1)) (fun j => η * (1 - η) ^ j) (η * (1 - η) ^ m) fun j hj =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one nonneg (sub_le_self _ h.1)
        (Nat.le_of_lt_succ (mem_range.1 hj))) h.1
  have total : atLeastOnce (m + 1) η = 1 - (1 - η) ^ m + (1 - η) ^ m * η := by rw [atLeastOnce]; ring
  have u₀ := pow_nonneg nonneg m
  have u₁ := pow_le_one₀ (n := m) nonneg (sub_le_self _ h.1)
  generalize (1 - η) ^ m = u, atLeastOnce (m + 1) η = p at *
  have last : η * u / l ≤ 1 / ((m + 1 : ℕ) * l) * p := by
    rw [one_div_mul_eq_div, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).2 exactly) hl.le
  have last₀ : 0 ≤ η * u / l := div_nonneg (mul_nonneg h.1 u₀) hl.le
  have part : u * x ≤ u * η + q * l + u * (η * u / l) := by
    rcases u₀.eq_or_lt with rfl | pos
    · simpa using mul_nonneg hq hl.le
    · exact (mul_le_mul_of_nonneg_left (bound (l / u) (by positivity)) u₀).trans_eq (by field_simp)
  linarith [mul_le_of_le_one_left last₀ u₁, mul_le_of_le_one_right (sub_nonneg.2 u₁) le_one]

/-- The best choice of `l`. -/
theorem le_two_mul_sqrt {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (bound : ∀ l > 0, x ≤ a * l + b / l) :
    x ≤ 2 * √(a * b) := by
  by_contra lt
  rw [not_le] at lt
  have root := Real.sqrt_nonneg (a * b)
  have pos : 0 < x := by linarith
  have square : 4 * (a * b) < x ^ 2 := by nlinarith [Real.sq_sqrt (mul_nonneg ha hb)]
  rcases ha.eq_or_lt with rfl | ha
  · have := bound ((b + 1) / x) (by positivity)
    rw [zero_mul, zero_add, le_div_iff₀ (by positivity), mul_div_cancel₀ _ pos.ne'] at this
    linarith
  · have := bound (x / (2 * a)) (by positivity)
    rw [show a * (x / (2 * a)) + b / (x / (2 * a)) = (x ^ 2 + 4 * (a * b)) / (2 * x) by field_simp; ring,
      le_div_iff₀ (by positivity)] at this
    linarith

end EKEM
