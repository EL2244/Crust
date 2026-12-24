import Shared.LinearAlgebra.Estimates
import RandomShortening.Bias.Flat

/-!
# Few codewords notice the forbidden positions (Lemma 5.3)

The bias of a codeword can grow when the forbidden positions are removed. It grows noticeably for at most `2 ^ g` codewords,
because codewords are nearly orthogonal; and even these stay far from constant.
-/

noncomputable section

namespace RandomShortening.Bias

open Classical Finset

variable {F : Type} {d : ℕ} (p : Params F)

/-- A bias counts as large if it is above this threshold, which is about the cube root of `β`. -/
def threshold : ℝ := 2⁻¹ ^ (p.g / 3)

theorem threshold_pos : 0 < threshold p := by unfold threshold; positivity

/-- A factor `q` costs `a` bits. -/
theorem card_mul_le {m n : ℕ} (h : p.a + m ≤ n) : Nat.card F * (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ m :=
  calc Nat.card F * (2⁻¹ : ℝ) ^ n ≤ 2 ^ p.a * 2⁻¹ ^ (p.a + m) :=
        mul_le_mul (by exact_mod_cast p.card_le) (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
          (by positivity) (by positivity)
    _ = 2⁻¹ ^ m := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

/-- Factors this close to `1`, one for each row of a run, do not add up to much. -/
theorem one_add_pow_le_two {b n : ℕ} (hb : b ≤ 2 * 2 ^ p.κ) (hn : p.κ + p.a + 2 ≤ n) :
    (1 + Nat.card F * (2⁻¹ : ℝ) ^ n) ^ b ≤ 2 := by
  have nonneg : 0 ≤ Nat.card F * (2⁻¹ : ℝ) ^ n := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have small : b * (Nat.card F * (2⁻¹ : ℝ) ^ n) ≤ 1 / 2 :=
    calc _ ≤ 2 * 2 ^ p.κ * (2⁻¹ : ℝ) ^ (p.κ + 2) :=
          mul_le_mul (by exact_mod_cast hb) (card_mul_le p (by omega)) nonneg (by positivity)
      _ = 1 / 2 := by rw [pow_add, mul_assoc, ← mul_assoc (2 ^ p.κ), ← mul_pow]; norm_num
  exact (Real.one_add_pow_le_one_add_two_mul nonneg (by linarith)).trans (by linarith)

variable [Field F] [Fintype F] {p} {β : ℝ} {ν P : Law (Fin d → F)}

/-- Two codewords that are not proportional are nearly orthogonal. -/
theorem abs_correlation_le (small : ∀ c : Module.Dual F (Fin d → F), c ≠ 0 → |bias P c| ≤ β) {c c' : Fin d → F}
    (h : ∀ r : F, r • c ≠ c') : |P.ex fun x => sign (c ⬝ᵥ x) * sign (c' ⬝ᵥ x)| ≤ β := by
  have : (P.ex fun x => sign (c ⬝ᵥ x) * sign (c' ⬝ᵥ x)) = (scalar F).ex fun t => bias P (form (c + t • c')) := by
    simp only [bias_form, ← ex_sign_add_mul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact Law.ex_comm ..
  rw [this]
  refine (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun t ht => small _ (form_ne_zero fun zero => h (-t⁻¹) ?_))
  rw [eq_neg_of_add_eq_zero_left zero, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (ne_zero_of_mem_scalar ht)]

/-- So a sum of many codewords, with any signs, is small at most rows. -/
theorem ex_sum_sq_le (small : ∀ c : Module.Dual F (Fin d → F), c ≠ 0 → |bias P c| ≤ β) (hβ : 0 ≤ β)
    (S : Finset (Fin d → F)) {ε : (Fin d → F) → ℝ} (hε : ∀ c, |ε c| = 1) :
    (P.ex fun x => (∑ c ∈ S, ε c * sign (c ⬝ᵥ x)) ^ 2) ≤ #S * (Nat.card F + #S * β) := by
  simp only [sq, sum_mul_sum, Law.ex_sum, mul_mul_mul_comm (ε _), Law.ex_const_mul]
  refine (sum_le_card_nsmul _ _ _ fun c _ => ?_).trans_eq (nsmul_eq_mul ..)
  let line : Finset (Fin d → F) := univ.image fun r : F => r • c
  calc _ ≤ ∑ c' ∈ S, ((if c' ∈ line then 1 else 0) + β) := sum_le_sum fun c' _ => (le_abs_self _).trans ?_
    _ = #(S.filter (· ∈ line)) + #S * β := by rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul]
    _ ≤ Nat.card F + #S * β := by
        have : #(S.filter (· ∈ line)) ≤ Nat.card F :=
          (card_le_card fun _ h => (mem_filter.1 h).2).trans (card_image_le.trans (by simp))
        exact add_le_add (Nat.cast_le.2 this) le_rfl
  rw [abs_mul, abs_mul, hε, hε, one_mul, one_mul]
  split_ifs with h
  · refine P.abs_ex_le_const fun x => ?_
    rw [abs_mul]
    linarith [mul_le_one₀ (abs_sign_le_one (c ⬝ᵥ x)) (abs_nonneg _) (abs_sign_le_one (c' ⬝ᵥ x))]
  · rw [zero_add]
    exact abs_correlation_le small fun r e => h (mem_image.2 ⟨r, mem_univ r, e⟩)

variable (p) in
/-- The codewords of large bias. -/
def large (ν : Law (Fin d → F)) : Finset (Fin d → F) := {c | threshold p < |bias ν (form c)|}

/-- **Lemma 5.3.** At most `2 ^ g` codewords have a large bias. -/
theorem card_large_le (h : SmallBias F p.β ν) : (#(large p ν) : ℝ) ≤ 2 ^ p.g := by
  obtain ⟨P, small, dense⟩ := h
  have phase (c : Fin d → F) : ∃ ε : ℝ, |ε| = 1 ∧ ε * bias ν (form c) = |bias ν (form c)| := by
    rcases abs_choice (bias ν (form c)) with h | h
    exacts [⟨1, by simp [h]⟩, ⟨-1, by simp [h]⟩]
  choose ε hε aligned using phase
  have mean : #(large p ν) * threshold p ≤ ν.ex fun x => ∑ c ∈ large p ν, ε c * sign (c ⬝ᵥ x) := by
    simp only [Law.ex_sum, Law.ex_const_mul, ← bias_form, aligned]
    exact (nsmul_eq_mul ..).ge.trans (card_nsmul_le_sum _ _ _ fun c hc => (mem_filter.1 hc).2.le)
  have second := ex_sum_sq_le small p.β_pos.le (large p ν) hε
  have hM : (0 : ℝ) ≤ #(large p ν) := Nat.cast_nonneg _
  have pos := threshold_pos p
  generalize (#(large p ν) : ℝ) = M at *
  have cauchy : (M * threshold p) ^ 2 ≤ 64 / 63 * (M * (Nat.card F + M * p.β)) :=
    (pow_le_pow_left₀ (by positivity) mean 2).trans <| (ν.ex_sq_le _).trans <|
      (Law.ex_le_mul_ex_of_mass_le dense fun _ => sq_nonneg _).trans (by linarith)
  -- The rest is arithmetic: `β` is below the cube of the threshold, and the threshold is below `1 / 4q`.
  have sizes := p.sizes
  have hq : Nat.card F * threshold p ≤ 2⁻¹ ^ 2 := card_mul_le p (by omega)
  have ht : threshold p ≤ 2⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hβ : p.β ≤ threshold p ^ 3 := by
    rw [threshold, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rcases hM.eq_or_lt with rfl | hM
  · positivity
  have linear : M * threshold p ^ 2 ≤ 64 / 63 * (Nat.card F + M * p.β) := le_of_mul_le_mul_left (by linarith) hM
  have : M * p.β ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right linear pos.le, mul_le_mul_of_nonneg_left hβ hM.le,
      mul_le_mul_of_nonneg_left ht (mul_pos hM p.β_pos).le]
  rwa [Params.β, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at this

/-- To bound a sum over the nonzero codewords, it is enough to have a weak bound for all and a good one at small bias. -/
theorem sum_le_of_few_large [DecidableEq F] (h : SmallBias F p.β ν) {φ : (Fin d → F) → ℝ} {weak good : ℝ}
    (h₁ : 0 ≤ weak) (h₂ : 0 ≤ good) (all : ∀ c ≠ 0, φ c ≤ weak)
    (most : ∀ c, |bias ν (form c)| ≤ threshold p → φ c ≤ good) :
    ∑ c ∈ univ.erase 0, φ c ≤ 2 ^ p.g * weak + (Nat.card F : ℝ) ^ d * good := by
  calc ∑ c ∈ univ.erase 0, φ c ≤ ∑ c ∈ univ.erase 0, ((if c ∈ large p ν then weak else 0) + good) :=
        sum_le_sum fun c hc => by
          split_ifs with big
          · linarith [all c (ne_of_mem_erase hc)]
          · linarith [most c (by simpa [large] using big)]
    _ ≤ ∑ c, ((if c ∈ large p ν then weak else 0) + good) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => by split_ifs <;> linarith
    _ = #(large p ν) * weak + (Nat.card F : ℝ) ^ d * good := by simp [sum_add_distrib]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (card_large_le h) h₁) le_rfl

/-- **Lemma 5.3, last claim.** For a nonzero codeword, `1 + (q - 1) |bias|` is at most `q ^ (2/3)`. -/
theorem one_add_bias_cube_le (h : SmallBias F p.β ν) {c : Module.Dual F (Fin d → F)} (hc : c ≠ 0) :
    (1 + (Nat.card F - 1) * |bias ν c|) ^ 3 ≤ (Nat.card F : ℝ) ^ 2 := by
  obtain ⟨P, small, dense⟩ := h
  have hq := two_le_card F
  have pos : (0 : ℝ) < Nat.card F - 1 := by linarith
  have scaled (μ : Law (Fin d → F)) : (Nat.card F - 1) * |bias μ c| = |Nat.card F * μ.pr (c · = 0) - 1| := by
    rw [bias, abs_div, abs_of_pos pos, mul_div_cancel₀ _ pos.ne']
  have hβ : Nat.card F * p.β ≤ 2⁻¹ ^ 2 := card_mul_le p (by have := p.sizes; omega)
  obtain ⟨lower, upper⟩ : -(1 / 4) ≤ Nat.card F * P.pr (c · = 0) - 1 ∧ Nat.card F * P.pr (c · = 0) - 1 ≤ 1 / 4 := by
    rw [← abs_le, ← scaled]
    linarith [mul_le_mul_of_nonneg_left (small c hc) pos.le, p.β_pos]
  have zeros := mul_le_mul_of_nonneg_left (Law.pr_le_mul_pr_of_mass_le dense (c · = 0)) (Nat.cast_nonneg (Nat.card F))
  have others := Law.pr_le_mul_pr_of_mass_le dense (¬c · = 0)
  rw [Law.pr_not, Law.pr_not] at others
  rw [scaled]
  rcases hq.eq_or_lt with two | three
  · rw [← two] at lower upper zeros ⊢
    have : |2 * ν.pr (c · = 0) - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl this) 3).trans (by norm_num)
  · have three : (3 : ℝ) ≤ Nat.card F := by exact_mod_cast (by exact_mod_cast three : 2 < Nat.card F)
    have : |Nat.card F * ν.pr (c · = 0) - 1| ≤ 1 :=
      abs_le.2 ⟨by linarith [mul_nonneg (Nat.cast_nonneg (Nat.card F)) (ν.pr_nonneg (c · = 0))], by linarith⟩
    exact (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl this) 3).trans
      ((pow_le_pow_left₀ (by norm_num) three 2).trans' (by norm_num))

end RandomShortening.Bias
