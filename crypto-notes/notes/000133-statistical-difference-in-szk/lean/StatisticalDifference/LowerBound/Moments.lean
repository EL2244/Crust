import StatisticalDifference.Definitions
import StatisticalDifference.LowerBound.Duality

/-!
# A yes-instance and a no-instance with almost the same moments (Lemma 7.4)

Take the two distributions of Lemma 7.3, give both the same mass at 1, and attach a random sign. The low moments are equal. So
are the high ones, nearly, because the distributions differ only on `[-1/2, 1/2]`.
-/

noncomputable section
namespace StatisticalDifference.LowerBound

/-- A distribution on `[-1, 1]` that is invariant under `x ↦ -x`. -/
structure IsSymmetricBias (μ : Law ℝ) : Prop where
  bounded : ∀ x ∈ μ.support, |x| ≤ 1
  symmetric : ∀ f : ℝ → ℝ, (μ.ex fun x => f (-x)) = μ.ex f

/-- Two symmetric distributions on `[-1, 1]`, all of whose moments agree to within `ε`. -/
structure MomentsMatch (μ ν : Law ℝ) (ε : ℝ) : Prop where
  left : IsSymmetricBias μ
  right : IsSymmetricBias ν
  close : ∀ k : ℕ, |μ.ex (· ^ k) - ν.ex (· ^ k)| ≤ ε

variable {μ ν : Law ℝ} {τ α β ε : ℝ}

theorem MomentsMatch.nonneg (h : MomentsMatch μ ν ε) : 0 ≤ ε := (abs_nonneg _).trans (h.close 0)

/-- Move the mass `τ` to the point 1, and attach a random sign. -/
def spread (τ : ℝ) (μ : Law ℝ) : Law ℝ := (mixture τ (.pure 1) μ).bind fun x => mixture (1 / 2) (.pure x) (.pure (-x))

theorem ex_spread (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (μ : Law ℝ) (f : ℝ → ℝ) :
    (spread τ μ).ex f = τ * ((f 1 + f (-1)) / 2) + (1 - τ) * μ.ex fun x => (f x + f (-x)) / 2 := by
  have sign (x : ℝ) : (mixture (1 / 2) (.pure x) (.pure (-x))).ex f = (f x + f (-x)) / 2 := by
    rw [ex_mixture (by norm_num) (by norm_num), Law.ex_pure, Law.ex_pure]
    ring
  simp only [spread, Law.ex_bind, sign, ex_mixture h0 h1, Law.ex_pure]

theorem isSymmetricBias_spread (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : OnLowerHalf μ) : IsSymmetricBias (spread τ μ) where
  bounded y hy := by
    obtain ⟨x, hx, hy⟩ := Law.mem_support_bind.1 hy
    have le : |x| ≤ 1 := forall_mem_mixture (P := (|·| ≤ 1)) (by simp)
      (fun x hx => abs_le.2 ⟨by linarith [(h x hx).1], by linarith [(h x hx).2]⟩) x hx
    exact forall_mem_mixture (P := (|·| ≤ 1)) (by simpa) (by simpa) y hy
  symmetric f := by simp only [ex_spread h0 h1, neg_neg, add_comm (f (-_))]

theorem ex_abs_spread (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h : OnLowerHalf μ) :
    ((spread τ μ).ex fun x => |x|) = τ + (1 - τ) * μ.ex fun x => x := by
  simp only [ex_spread h0 h1, abs_neg, add_self_div_two, abs_one, mul_one]
  rw [μ.ex_congr_support fun x hx => abs_of_nonneg (h x hx).1]

theorem momentsMatch_spread {K : ℕ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hμ : OnLowerHalf μ) (hν : OnLowerHalf ν)
    (equal : ∀ k ≤ K, μ.ex (· ^ (2 * k)) = ν.ex (· ^ (2 * k))) (small : (1 / 2) ^ (2 * (K + 1)) ≤ ε) :
    MomentsMatch (spread τ μ) (spread τ ν) ε := by
  refine ⟨isSymmetricBias_spread h0 h1 hμ, isSymmetricBias_spread h0 h1 hν, fun n => ?_⟩
  have ε0 : 0 ≤ ε := le_trans (by positivity) small
  rcases (Nat.even_or_odd n).symm with odd | even
  · simpa [ex_spread h0 h1, odd.neg_pow] using ε0
  simp only [ex_spread h0 h1, even.neg_pow, add_self_div_two, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
  obtain ⟨k, rfl⟩ := even.two_dvd
  rcases le_or_gt k K with low | high
  · rwa [equal k low, sub_self, abs_zero]
  have tiny {μ : Law ℝ} (h : OnLowerHalf μ) : 0 ≤ μ.ex (· ^ (2 * k)) ∧ μ.ex (· ^ (2 * k)) ≤ ε :=
    ⟨μ.ex_nonneg _ even.pow_nonneg, μ.ex_le_const_support fun x hx => (pow_le_pow_left₀ (h x hx).1 (h x hx).2 _).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans small)⟩
  exact abs_le.2 ⟨by linarith [(tiny hμ).1, (tiny hν).2], by linarith [(tiny hμ).2, (tiny hν).1]⟩

/-- The mass `τ = max 0 (β - γ)` leaves thresholds `α - τ` and `β - τ` that are at least a factor of 2 apart, and lowers `R` by
at most a constant factor. -/
theorem exists_common_mass (β0 : 0 ≤ β) (gap : β < α) (α1 : α ≤ 1) (large : 16 ≤ R α β) :
    ∃ τ, 0 ≤ τ ∧ (α - β) ^ 2 ≤ β - τ ∧ R α β * (α - τ) ^ 2 ≤ 4 * ((β - τ) * (1 - τ)) := by
  have α0 := β0.trans_lt gap
  have γ0 := sub_pos.2 gap
  have R0 : 0 ≤ R α β := by linarith
  have eq : R α β * (α * (α - β)) = β * (1 - α) := div_mul_cancel₀ _ (mul_pos α0 γ0).ne'
  generalize R α β = r at *
  rcases le_total β (α - β) with wide | narrow
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right large (mul_pos α0 γ0).le, mul_pos α0 γ0, mul_nonneg β0 γ0.le, mul_nonneg β0 α0.le]
    · linarith [mul_nonneg (mul_nonneg R0 α0.le) (sub_nonneg.2 wide), mul_nonneg β0 α0.le]
  · refine ⟨β - (α - β), by linarith, ?_, ?_⟩
    · linarith [mul_le_of_le_one_right γ0.le (by linarith : α - β ≤ 1)]
    · have : r * (α - β) ≤ 1 - α := le_of_mul_le_mul_left (by linarith [mul_nonneg γ0.le (sub_nonneg.2 α1)]) α0
      linarith [mul_le_mul_of_nonneg_left this γ0.le, mul_nonneg γ0.le (sub_nonneg.2 α1), mul_pos γ0 γ0]

/-- **Lemma 7.4.** The averages of `|x|` lie on opposite sides of the gap, and yet all moments agree to within
`2 ^ (-R / 128)`. -/
theorem exists_momentsMatch (β0 : 0 ≤ β) (gap : β < α) (α1 : α ≤ 1) (large : 16 ≤ R α β) :
    ∃ μ ν, MomentsMatch μ ν (1 / 2 ^ (R α β / 128)) ∧
      α + (α - β) ^ 2 / 2 ≤ (μ.ex fun x => |x|) ∧ (ν.ex fun x => |x|) ≤ β - (α - β) ^ 2 / 2 := by
  obtain ⟨τ, τ0, room, ratio⟩ := exists_common_mass β0 gap α1 large
  generalize R α β = r at *
  have τβ : 0 < β - τ := (pow_pos (sub_pos.2 gap) 2).trans_le room
  have rest : 0 < 1 - τ := by linarith
  obtain ⟨a, ha⟩ : ∃ a, (1 - τ) * a = 2 * (α - τ) := ⟨_, mul_div_cancel₀ _ rest.ne'⟩
  obtain ⟨b, hb⟩ : ∃ b, (1 - τ) * b = (β - τ) / 2 := ⟨_, mul_div_cancel₀ _ rest.ne'⟩
  have b0 : 0 < b := lt_of_mul_lt_mul_left (by linarith) rest.le
  have apart : 4 * b ≤ a := le_of_mul_le_mul_left (by linarith) rest
  have order : r * a ^ 2 ≤ 32 * b := le_of_mul_le_mul_left (a := (1 - τ) ^ 2) (calc
    _ = r * ((1 - τ) * a) ^ 2 := by ring
    _ ≤ 32 * (1 - τ) * ((1 - τ) * b) := by rw [ha, hb]; linarith
    _ = _ := by ring) (pow_pos rest 2)
  have half : a ≤ 1 / 2 :=
    le_of_mul_le_mul_left (a := a) (by linarith [mul_le_mul_of_nonneg_right large (sq_nonneg a)]) (by linarith)
  obtain ⟨μ, ν, hμ, hν, far, near, equal⟩ := exists_equal_even_moments (K := ⌊r / 256⌋₊) b0 (by linarith) half
    (by linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith : 0 ≤ r / 256)) (sq_nonneg a)])
  have τ1 : τ ≤ 1 := by linarith
  refine ⟨spread τ μ, spread τ ν, momentsMatch_spread τ0 τ1 hμ hν equal ?_, ?_, ?_⟩
  · rw [div_pow, one_pow, ← Real.rpow_natCast]
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith [Nat.lt_floor_add_one (r / 256)]))
  · rw [ex_abs_spread τ0 τ1 hμ]
    linarith [mul_le_mul_of_nonneg_left far rest.le]
  · rw [ex_abs_spread τ0 τ1 hν]
    linarith [mul_le_mul_of_nonneg_left near rest.le]

end StatisticalDifference.LowerBound
