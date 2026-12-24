import EKEX.Quantum.Rules
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Events

/-! # Two ways to amplify a guess -/

noncomputable section
namespace EKEX.Inverter
open Complexity Real
variable {G : GateSet} {w n M ψ x : ℝ}

/-- An attempt that answers with a probability between `w / n` and `1 / n` can be made to answer with probability `ψ`, at `M` times its
cost. -/
def Amplifies (G : GateSet) (w n M ψ : ℝ) : Prop :=
  ∀ {α β : Type} [Bits α] [Bits β] [Faithful β] (K : LongHash → α → Law (Option β)) (R : ℝ),
    Quantum G K R → 2 ^ 130 ≤ R → M * R ≤ 2 ^ 890 → len α + len β ≤ 2 ^ 60 →
    ∃ K' : LongHash → α → Law (Option β), Quantum G K' (M * R) ∧ ∀ H x,
      w / n ≤ (K H x).pr (· ≠ none) → (K H x).pr (· ≠ none) ≤ 1 / n → ψ ≤ (K' H x).pr (AnswerOf (K H x))

/-- If the probability is known almost exactly, one round of amplitude amplification will do. -/
theorem amplifies_once {m : ℕ} {s : ℝ} (odd : Odd m) (many : 2 ^ 84 ≤ n) (x0 : 0 < x) (enough : x ^ 2 * n ≤ m ^ 2 * w)
    (notMore : (m : ℝ) ^ 2 ≤ 2.25 * n) (s0 : 0 ≤ s) (sine : s ≤ max (x - x ^ 3 / 6) (1 - (1.5708 - x) ^ 2 / 2)) :
    Amplifies G w n (1.001 * m) (s ^ 2 - 1 / 2 ^ 30) := by
  intro α β _ _ _ K R runs large small _
  have m0 := m.cast_nonneg (α := ℝ)
  obtain ⟨K', cost, wins⟩ := runs.amplify (by linarith only [large]) odd
    (le_trans (by linarith only [mul_nonneg m0 runs.nonneg]) (small.trans (pow_le_pow_right₀ one_le_two (by omega))))
  refine ⟨K', cost, fun H y low high => ?_⟩
  have n0 : 0 < n := by linarith only [many]
  obtain ⟨θ, θ0, θ1, angle⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ (K H y).pr (· ≠ none) = sin θ ^ 2 :=
    ⟨arcsin √((K H y).pr (· ≠ none)), arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _, by
      rw [sin_arcsin (le_trans (by norm_num) (sqrt_nonneg _)) ((sqrt_le_left zero_le_one).2 (by simpa using Law.pr_le_one _ _)),
        sq_sqrt (Law.pr_nonneg _ _)]⟩
  rw [angle] at low high
  have jordan := mul_le_sin θ0 θ1
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at jordan
  have sin0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi θ0 (by linarith only [θ1, pi_pos])
  have slight : sin θ ≤ 0.1 := le_of_sq_le_sq (high.trans ((div_le_iff₀ n0).2 (by linarith only [many]))) (by norm_num)
  have θ2 : θ ≤ 0.2 := by nlinarith only [jordan, slight, pi_lt_four, sin0]
  have close : θ ≤ 1.01 * sin θ := by
    rcases θ0.eq_or_lt with rfl | pos
    · simp
    · nlinarith only [sin_gt_sub_cube pos, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ θ0 θ2 2) θ0, θ0]
  have above : x ≤ m * θ := (le_of_sq_le_sq (le_trans (by rwa [← mul_div_assoc, le_div_iff₀ n0])
    ((mul_le_mul_of_nonneg_left low (sq_nonneg (m : ℝ))).trans_eq (mul_pow _ _ 2).symm)) (mul_nonneg m0 sin0)).trans
      (mul_le_mul_of_nonneg_left (sin_le θ0) m0)
  have below : m * θ ≤ π / 2 := by
    have : m * sin θ ≤ 1.5 := le_of_sq_le_sq ((mul_pow _ _ 2).trans_le ((mul_le_mul_of_nonneg_left high (sq_nonneg (m : ℝ))).trans
      (by rw [mul_one_div, div_le_iff₀ n0]; linarith only [notMore]))) (by norm_num)
    linarith only [this, mul_le_mul_of_nonneg_left close m0, pi_gt_d2]
  have value : s ≤ sin (m * θ) := by
    refine (sine.trans (max_le (sin_gt_sub_cube x0).le ?_)).trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [x0, pi_pos]) below above)
    rw [← cos_pi_div_two_sub]
    exact le_trans (by nlinarith only [above, below, pi_lt_d4]) one_sub_sq_div_two_le_cos
  linarith only [wins H y θ angle, pow_le_pow_left₀ s0 value 2]

/-- Otherwise we search, with rounds of halving length. -/
theorem amplifies_search (many : 2 ^ 84 ≤ n) (M1 : 1 ≤ M) (x0 : 1.6 ≤ x) (x1 : x ≤ 2.57) (enough : x ^ 2 * n ≤ M ^ 2 * w)
    (cap : ψ ≤ 0.95) (sine : (1 - (x - 1.5708) ^ 2 / 2 + (x - 1.57) ^ 4 * (5 / 96)) ^ 2 ≤ (0.9999 - ψ) * x ^ 2) :
    Amplifies G w n (1.001 * M + 2001) ψ := by
  intro α β _ _ _ K R runs large small short
  have R0 := runs.nonneg
  obtain ⟨K', cost, wins⟩ := runs.search (by linarith only [large]) M1 (le_trans (by nlinarith only [M1, R0]) small)
  have n0 : 0 < n := by linarith only [many]
  have pos : 0 < x := by linarith only [x0]
  have short' : (len α + len β : ℝ) ≤ 2 ^ 60 := by exact_mod_cast short
  refine ⟨K', cost.mono (by linarith only [short', large]), fun H y low high => le_trans ?_ (wins H y x
    (high.trans (one_div_le_one_div_of_le (by positivity) many)) pos
    (le_trans (by rwa [← mul_div_assoc, le_div_iff₀ n0]) (mul_le_mul_of_nonneg_left low (sq_nonneg M))))⟩
  have d0 : x - 1.5708 ≤ x - π / 2 := by linarith only [pi_lt_d4]
  have d1 : x - π / 2 ≤ x - 1.57 := by linarith only [pi_gt_d2]
  have nonneg : 0 ≤ x - 1.5708 := by linarith only [x0]
  have taylor := (abs_le.1 (cos_bound (x := x - π / 2) (by rw [abs_of_nonneg (nonneg.trans d0)]; linarith only [d1, x1]))).2
  rw [abs_of_nonneg (nonneg.trans d0), cos_sub_pi_div_two] at taylor
  have : (sin x / x) ^ 2 ≤ 0.9999 - ψ := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi pos.le (by linarith only [x1, pi_gt_three]))
      (by linarith only [taylor, pow_le_pow_left₀ nonneg d0 2, pow_le_pow_left₀ (nonneg.trans d0) d1 4]) 2).trans sine
  rw [le_sub_iff_add_le]
  exact le_min (by linarith only [cap]) (by linarith only [this])

end EKEX.Inverter
