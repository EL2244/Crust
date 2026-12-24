import ThresholdCircuits.LowerBounds.CircuitMatrix
import ThresholdCircuits.LowerBounds.SignRank

/-!
# Inner product is hard for depth-two threshold circuits

A circuit gives a random matrix of low rank whose signs are right on average. After a random shift, each sign is right
with probability above one half, and the bound on probabilistic sign rank applies.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Real Filter

variable {n : ℕ}

/-- Draw a matrix, and shift it at random. -/
def shiftedLaw (μ : Law (Bits n → Bits n → ℝ)) : Law (Matrix (Bits n) (Bits n) ℝ) :=
  (unif (Bits n × Bits n)).bind fun s => μ.map fun P => .of (shifted P s)

/-- A sign of the shifted matrix is wrong only if the function `f` errs at a random entry, or the matrix disagrees with
`f` there. -/
theorem pr_wrong_sign_le {μ : Law (Bits n → Bits n → ℝ)} {f : Bits n → Bits n → Bool} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x y, (μ.pr fun P => ¬0 < P x y * if f x y then -1 else 1) ≤ δ) (x y : Bits n) :
    ((shiftedLaw μ).pr fun P => ¬0 < P x y * walshHadamard ℝ n x y) ≤
      δ + (1 - fraction fun x y => f x y = innerProduct x y) := by
  rw [← pr_shift _ x y, ← Law.pr_not, shiftedLaw, Law.pr_bind]
  refine Law.ex_le_add_pr _ hδ (fun _ => Law.pr_le_one _ _) fun s right => le_trans ?_ (h (x + s.1) (y + s.2))
  rw [Law.pr_map, not_not.1 right, ← hadamard_apply, ← shiftSign_mul_hadamard s x y]
  rcases shiftSign_eq (F := ℝ) s x y with sign | sign <;> simp [shifted, sign]

/-- Shifting changes neither the rank nor the sizes of the entries. -/
theorem shiftedLaw_bounds {μ : Law (Bits n → Bits n → ℝ)} {R B : ℕ}
    (always : ∀ P ∈ μ.support, LowRank ℝ P R ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ B) :
    ∀ P ∈ (shiftedLaw μ).support, P.rank ≤ R ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ (B : ℝ) := by
  intro P mem
  obtain ⟨s, -, mem⟩ := Law.mem_support_bind.1 mem
  obtain ⟨P, drawn, rfl⟩ := Law.mem_support_map.1 mem
  refine ⟨lowRank_iff_rank_le.1 ((always P drawn).1.shifted s), fun x y => ?_⟩
  rw [rpow_natCast]
  rcases shiftSign_eq (F := ℝ) s x y with sign | sign <;> simpa [shifted, sign] using (always P drawn).2 _ _

/-- If each sign is right with advantage `α / 2`, the signs have the gap `α`. -/
theorem SignsHaveGap.of_rarely_wrong {μ : Law (Matrix (Bits n) (Bits n) ℝ)} {α : ℝ} (hα : 0 < α)
    (wrong : ∀ x y, (μ.pr fun P => ¬0 < P x y * walshHadamard ℝ n x y) ≤ 1 / 2 - α / 2) :
    SignsHaveGap μ (1 / 2 - α / 2) α where
  pos := hα
  ones x y one := by
    have := wrong x y
    simp only [one, mul_one, Law.pr_not] at this
    linarith
  others x y minus := le_trans (Law.pr_mono _ fun P pos => by rw [minus]; linarith) (wrong x y)

/-- If the hash functions take about `2 S² / α` values, the rank is polynomial in `S / α`. -/
private theorem rank_le_pow {S q α : ℝ} (hS : 2 ≤ S) (hα : 0 < α) (le : α ≤ 1) (hq : 0 ≤ q)
    (upper : q < 2 * S * (S / α) + 1) : 2 * (S ^ 2 * q + 2) / α ≤ (S / α) ^ 10 := by
  have wide : S ≤ S / α := le_div_self (by positivity) hα le
  have inverse : 2 / α ≤ S / α := by gcongr
  rw [mul_div_right_comm]
  generalize S / α = t at wide inverse upper
  have ht := hS.trans wide
  have : q ≤ 3 * t ^ 2 := by nlinarith only [upper, wide, ht]
  calc _ ≤ t * (t ^ 2 * (3 * t ^ 2) + t ^ 4) := by gcongr; exact ht.trans (le_self_pow₀ (by linarith) (by decide))
    _ = 2 ^ 2 * t ^ 5 := by ring
    _ ≤ t ^ 2 * t ^ 5 := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by decide)

/-- **The trade-off between size and advantage.** -/
theorem circuitTradeoff (h : PolynomialExists) : CircuitTradeoff := by
  obtain ⟨c, hc, bound⟩ := sign_rank_bound h
  refine ⟨c / 1000, by positivity, fun n hn α hα C agree => ?_⟩
  have le : α ≤ 1 := by linarith [agree.trans (fraction_le_one _)]
  obtain ⟨S, eq, inputs⟩ : ∃ S : ℕ, (2 * C.size * n : ℝ) = S ∧ n + n + C.width ≤ S :=
    ⟨2 * C.size * n, by push_cast; rfl, by rw [DepthTwoCircuit.size]; nlinarith only [hn]⟩
  have two : 2 ≤ S := by omega
  have hS : (2 : ℝ) ≤ S := by exact_mod_cast two
  -- Hashing to `q` values loses half of the advantage.
  obtain ⟨q, lower, upper⟩ : ∃ q : ℕ, 2 * S * (S / α) ≤ q ∧ q < 2 * S * (S / α) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hq : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) lower
  have : NeZero q := ⟨(Nat.cast_pos.1 hq).ne'⟩
  have half : (S : ℝ) ^ 2 / q ≤ α / 2 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) lower).trans_eq (by field_simp)
  obtain ⟨μ, always, rarely⟩ := exists_random_matrix C two (by omega) inputs q
  have gap : SignsHaveGap (shiftedLaw μ) (1 / 2 - α / 2) α :=
    .of_rarely_wrong hα fun x y => by linarith [pr_wrong_sign_le (by positivity) rarely x y]
  have range : (2 : ℝ) ≤ (S ^ 10 : ℕ) := by exact_mod_cast two.trans (Nat.le_self_pow (by decide) S)
  have root := bound n hn (S ^ 2 * q + 2) _ _ _ _ (by omega) range (shiftedLaw_bounds always) gap
  -- Both logarithms are within a factor 10 of those in the statement.
  have rank : 2 * (S ^ 2 * q + 2 : ℕ) / α ≤ (S / α) ^ 10 := by push_cast; exact rank_le_pow hS hα le hq.le upper
  have nonneg : 0 ≤ logb 2 (2 / α) := logb_nonneg one_lt_two ((one_le_div hα).2 (by linarith))
  have := root.trans (mul_le_mul_of_nonneg_left (logb_two_le_logb_two (by positivity) rank) (by positivity))
  rw [Nat.cast_pow, logb_pow, logb_pow] at this
  rw [eq]
  push_cast at this
  linarith only [this]

/-- **For a constant advantage,** the trade-off says that the cube of `log (s n)` is `Ω(n ^ (1/4))`. -/
theorem innerProductIsHard (h : CircuitTradeoff) : InnerProductIsHard := by
  obtain ⟨c, hc, bound⟩ := h
  intro α₀ pos
  obtain ⟨α, hα, le, le₀⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ α₀ :=
    ⟨min 1 α₀, lt_min one_pos pos, min_le_left _ _, min_le_right _ _⟩
  have nonneg : 0 ≤ logb 2 (2 / α) := logb_nonneg one_lt_two ((one_le_div hα).2 (by linarith))
  obtain ⟨K, one, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ α⁻¹ ^ 6 * logb 2 (2 / α) / c ≤ K := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨c', hc', large⟩ :=
    eventually_two_rpow_le (β := 1 / 12) (by norm_num) (one_pos.trans_le one) (div_pos two_pos hα)
  refine ⟨c', hc', ?_⟩
  filter_upwards [large, eventually_ge_atTop 1] with n large hn C agree
  have size : (1 : ℝ) ≤ 2 * C.size * n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos two_pos C.width.succ_pos) hn)
  have h₀ := logb_nonneg one_lt_two size
  have h₁ := logb_two_le_logb_two (one_pos.trans_le size) (le_div_self (zero_le_one.trans size) hα le)
  have h₂ : logb 2 (2 * C.size * n / α) ≤ logb 2 (2 / α * n * (C.size + 1)) :=
    logb_two_le_logb_two (div_pos (one_pos.trans_le size) hα)
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (lt_add_one (C.size : ℝ)).le (by positivity)))
  refine large _ ?_
  generalize logb 2 (2 / α * n * (C.size + 1)) = L at h₂
  have hL : 0 ≤ L := by linarith
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_left ?_ hc)
  calc _ = c * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← rpow_natCast, ← rpow_mul n.cast_nonneg]; norm_num
    _ ≤ _ := bound n hn α hα C (by linarith)
    _ ≤ c * K ^ 3 * L ^ 2 * L := by
      gcongr ?_ * ?_ ^ 2 * ?_
      all_goals first | linarith | exact (div_le_iff₀' hc).1 (hK.trans (le_self_pow₀ one three_ne_zero))
    _ = _ := by ring

end ThresholdCircuits.LowerBounds
