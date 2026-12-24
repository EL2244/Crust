import Majority.ParityShrinkage.Mass
import Majority.SmallFormulas

/-!
# Parameters

Section 13.1. There are four numbers 1 ≫ ε ≫ η ≫ 1/W ≫ γ, each a fixed power of ε. Our W plays the part of the paper's
w². A rate p has the thresholds l₀ < s₁ < s₂ < l₂, and its band consists of the gates with size between l₀ and l₂.
-/

noncomputable section

namespace Majority
open Complexity

/-- The parameters, with the relations between them that the proof uses. -/
structure Parameters where
  (ε η W γ : ℝ)
  ε_pos : 0 < ε
  ε_small : C₀ * ε ≤ 1 / 2
  η_eq : η = ε ^ 12
  /-- A segment is long enough to absorb the additive term of Lemma 12.3. -/
  W_large : (2 / η) ^ 513 ≤ η ^ 4 * W
  γ_eq : γ = η ^ 2 / W

namespace Parameters

variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Parameters) (p : ℝ)

/-- The lower edge of the band. Smaller subformulas rarely keep three variables. -/
def l₀ : ℝ := P.γ ^ 2 / p ^ 2

/-- Members up to this size are tiny, and few of them stay live. -/
def s₁ : ℝ := P.ε ^ 10 / p ^ 2

/-- Members above this size are large, and there are few of them. -/
def s₂ : ℝ := 1 / (P.η * p) ^ 2

/-- The upper edge of the band. Above it the formula is cut into segments. -/
def l₂ : ℝ := P.W / p ^ 2

/-- The total slack of the gates in the band. -/
def bandSlack (F : DeMorganFormula ι) : ℝ := mass (P.l₀ p) F - mass (P.l₂ p) F

/-- The sum of Φ over the members of intermediate size, which are neither tiny nor large. -/
def intermediate (F : DeMorganFormula ι) : ℝ := massAbove (P.s₁ p) (P.l₂ p) F - massAbove (P.s₂ p) (P.l₂ p) F

/-- What a unit of slack in the band costs us, through the defects that it causes. -/
def price : ℝ := 65536 * P.η / P.γ ^ 12

theorem ε_le : P.ε ≤ 1 / 2 := (le_mul_of_one_le_left P.ε_pos.le one_le_C₀).trans P.ε_small

theorem η_pos : 0 < P.η := P.η_eq ▸ pow_pos P.ε_pos _

theorem η_le_ε : P.η ≤ P.ε := P.η_eq ▸ pow_le_of_le_one P.ε_pos.le (by linarith [P.ε_le]) (by norm_num)

theorem η_le : P.η ≤ 1 / 2 := P.η_le_ε.trans P.ε_le

theorem one_le_η_mul_W : 1 ≤ P.η * P.W := by
  have h0 := P.η_pos
  have h : 1 ≤ P.η ^ 4 * P.W := (one_le_pow₀ ((one_le_div h0).2 (by linarith [P.η_le]))).trans P.W_large
  have hW : 0 < P.W := pos_of_mul_pos_right (one_pos.trans_le h) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_of_le_one h0.le (by linarith [P.η_le]) (by norm_num)) hW.le)

theorem one_le_W : 1 ≤ P.W := by nlinarith [P.one_le_η_mul_W, P.η_pos, P.η_le]

theorem W_pos : 0 < P.W := one_pos.trans_le P.one_le_W

theorem γ_pos : 0 < P.γ := P.γ_eq ▸ div_pos (pow_pos P.η_pos 2) P.W_pos

theorem γ_le_η_sq : P.γ ≤ P.η ^ 2 := P.γ_eq ▸ div_le_self (sq_nonneg _) P.one_le_W

theorem γ_le_η : P.γ ≤ P.η := by nlinarith [P.γ_le_η_sq, P.η_pos, P.η_le]

theorem γ_le_one : P.γ ≤ 1 := by linarith [P.γ_le_η, P.η_le]

theorem γ_small : C₀ * P.γ ≤ 1 := by nlinarith [P.γ_le_η, P.η_le_ε, P.ε_small, one_le_C₀]

theorem γ_mul_W_le : P.γ * P.W ≤ 1 := by
  rw [P.γ_eq, div_mul_cancel₀ _ P.W_pos.ne']
  nlinarith [P.η_pos, P.η_le]

variable {p}

theorem l₀_le_s₁ : P.l₀ p ≤ P.s₁ p :=
  div_le_div_of_nonneg_right (calc
    P.γ ^ 2 ≤ P.η := by nlinarith [P.γ_pos, P.γ_le_one, P.γ_le_η]
    _ ≤ P.ε ^ 10 := P.η_eq ▸ pow_le_pow_of_le_one P.ε_pos.le (by linarith [P.ε_le]) (by norm_num)) (sq_nonneg p)

theorem s₁_le_s₂ : P.s₁ p ≤ P.s₂ p := by
  rw [s₁, s₂, mul_pow, ← div_div]
  refine div_le_div_of_nonneg_right ((pow_le_one₀ P.ε_pos.le (by linarith [P.ε_le])).trans ?_) (sq_nonneg p)
  exact (one_le_div (pow_pos P.η_pos 2)).2 (by nlinarith [P.η_pos, P.η_le])

theorem l₀_le_l₂ : P.l₀ p ≤ P.l₂ p :=
  div_le_div_of_nonneg_right ((pow_le_one₀ P.γ_pos.le P.γ_le_one).trans P.one_le_W) (sq_nonneg p)

theorem bandSlack_nonneg (F : DeMorganFormula ι) : 0 ≤ P.bandSlack p F := sub_nonneg.2 (mass_anti F P.l₀_le_l₂)

theorem price_pos : 0 < P.price := div_pos (mul_pos (by norm_num) P.η_pos) (pow_pos P.γ_pos _)

end Parameters

end Majority
