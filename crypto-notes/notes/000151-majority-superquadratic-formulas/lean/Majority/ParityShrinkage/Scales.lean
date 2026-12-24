import Majority.ParityShrinkage.Waste

/-!
# Some scale is good

We try the rates γ, γ³, γ⁵, …, whose bands are disjoint. The slack of a band is mass that the formula loses, and so is
the Φ of the members of intermediate size. The formula has only as much mass to lose as it has leaves, so among many
scales there is one where it loses little of either kind.
-/

namespace Majority.Parameters
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Parameters)

/-- The rate at the scale `k`. -/
noncomputable def rate (k : ℕ) : ℝ := P.γ ^ (2 * k + 1)

theorem rate_pos (k : ℕ) : 0 < P.rate k := pow_pos P.γ_pos _

theorem rate_le (k : ℕ) : P.rate k ≤ P.γ := pow_le_of_le_one P.γ_pos.le P.γ_le_one (by omega)

/-- The bands are disjoint. -/
theorem l₂_le_l₀_succ (k : ℕ) : P.l₂ (P.rate k) ≤ P.l₀ (P.rate (k + 1)) := by
  have hγ := P.γ_pos; have hp := P.rate_pos k
  rw [l₂, l₀, show P.rate (k + 1) = P.γ ^ 2 * P.rate k by unfold rate; ring, mul_pow, ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).2 ?_) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left P.γ_mul_W_le (pow_pos hγ 3).le, mul_le_mul_of_nonneg_left P.γ_le_one (sq_nonneg P.γ)]

/-- What the formula loses at the scale `k`. -/
noncomputable def loss (k : ℕ) (F : DeMorganFormula ι) : ℝ := P.intermediate (P.rate k) F + P.price * P.bandSlack (P.rate k) F

/-- What it has left to lose when it comes to that scale. -/
noncomputable def reserve (k : ℕ) (F : DeMorganFormula ι) : ℝ :=
  massAbove (P.s₁ (P.rate k)) (P.l₂ (P.rate k)) F + 2 * P.price * mass (P.l₀ (P.rate k)) F

theorem reserve_succ_le (k : ℕ) (F : DeMorganFormula ι) :
    P.reserve (k + 1) F + P.loss k F ≤ P.reserve k F + 166 * C₀ * P.η * F.size := by
  have next := P.l₂_le_l₀_succ k
  have waste := P.massAbove_le_massAbove (P.rate_pos k) (P.rate_le k) (next.trans P.l₀_le_s₁) (next.trans P.l₀_le_l₂) F
  have slack := mul_le_mul_of_nonneg_left (mass_anti F next) P.price_pos.le
  unfold reserve loss intermediate bandSlack at *
  linarith

/-- **Lemma 13.7,** together with the bound on the slack in Lemma 13.6. -/
theorem sum_loss_le (K : ℕ) (F : DeMorganFormula ι) :
    ∑ k ∈ Finset.range K, P.loss k F ≤ (1 + 2 * P.price + 166 * C₀ * P.η * K) * F.size := by
  have telescope : P.reserve K F + ∑ k ∈ Finset.range K, P.loss k F ≤ P.reserve 0 F + 166 * C₀ * P.η * K * F.size := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ]; push_cast; linarith [P.reserve_succ_le K F]
  have price := mul_pos two_pos P.price_pos
  have last : 0 ≤ P.reserve K F := add_nonneg (massAbove_nonneg F) (mul_nonneg price.le (mass_nonneg F))
  have first : P.reserve 0 F ≤ F.size + 2 * P.price * F.size :=
    add_le_add (massAbove_le_size F) (mul_le_mul_of_nonneg_left (mass_le_size F) price.le)
  linarith

/-- Among γ⁻¹³ scales there is one at which the formula loses only O(η) of its size. -/
theorem exists_good_scale (F : DeMorganFormula ι) : ∃ k : ℕ, k < 1 / P.γ ^ 13 ∧ P.loss k F ≤ 167 * C₀ * P.η * F.size := by
  have hγ := P.γ_pos; have hη := P.η_pos
  have enough : 1 + 2 * P.price ≤ C₀ * P.η * ⌈1 / P.γ ^ 13⌉₊ := by
    have tiny : P.γ ≤ ((1 / 2) ^ 12) ^ 2 := P.γ_le_η_sq.trans (by rw [P.η_eq]; have := P.ε_pos; gcongr; exact P.ε_le)
    have big : 1 ≤ P.η / P.γ ^ 12 :=
      (one_le_div (by positivity)).2 ((pow_le_of_le_one hγ.le P.γ_le_one (by norm_num)).trans P.γ_le_η)
    calc _ ≤ 131073 * (P.η / P.γ ^ 12) := by rw [price, mul_div_assoc]; linarith
      _ = 131073 * P.γ * P.η * (1 / P.γ ^ 13) := by field_simp
      _ ≤ _ := by
        have := one_le_C₀
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hη.le) (Nat.le_ceil _) (by positivity) (by positivity)
  obtain ⟨k, hk, good⟩ := Finset.exists_le_of_sum_le (s := .range ⌈1 / P.γ ^ 13⌉₊) (f := fun k => P.loss k F)
    (g := fun _ => 167 * C₀ * P.η * F.size) ⟨0, Finset.mem_range.2 (Nat.ceil_pos.2 (by positivity))⟩ (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith [P.sum_loss_le ⌈1 / P.γ ^ 13⌉₊ F, mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg F.size)])
  exact ⟨k, Nat.lt_ceil.1 (Finset.mem_range.1 hk), good⟩

end Majority.Parameters
