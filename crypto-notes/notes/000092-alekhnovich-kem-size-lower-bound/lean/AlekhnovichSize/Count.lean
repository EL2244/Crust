import AlekhnovichSize.Statements
import Shared.Probability.Divergence.Binary
import Shared.Probability.Entropy.BinaryCalculus
import Shared.LinearAlgebra.MeanValue
import Shared.LinearAlgebra.Numerical

/-!
# The constants

At `φ = 0` the sphere-packing condition is Shannon's limit, so `c(0)` is the optimum of the count.

An upper bound on `c(φ)` takes one choice of parameters, but a lower bound has to cover every overlap `θ`. It rests on one fact: if
the bias of the shared bits is multiplied by `ρ`, then the table has to grow by at least `1 / ρ²`. So a computation at one overlap
settles a whole interval of larger ones, and a short ladder of such computations settles all of them.
-/

noncomputable section
namespace AlekhnovichSize
open Real Set

variable {φ α γ θ ρ p q a b : ℝ}

namespace Count

theorem flipRate_pos (h : 0 < θ) : 0 < flipRate θ :=
  div_pos (sub_pos.2 (exp_lt_one_iff.2 (by linarith))) two_pos

theorem flipRate_lt_half (θ : ℝ) : flipRate θ < 1 / 2 := by
  unfold flipRate
  linarith [exp_pos (-2 * θ)]

theorem capacity_pos (h : 0 < θ) : 0 < capacity (flipRate θ) :=
  sub_pos.2 (binaryEntropy_lt_one (flipRate_pos h).le (by linarith [flipRate_lt_half θ]) (flipRate_lt_half θ).ne)

theorem capacity_anti (h0 : 0 ≤ p) (le : p ≤ q) (half : q ≤ 1 / 2) : capacity q ≤ capacity p :=
  sub_le_sub_left (binaryEntropy_le_binaryEntropy h0 le half) _

theorem sizeConstant_le (hα : 0 < α) (hθ : 0 < θ) (h : SpherePacking φ α (flipRate θ)) : sizeConstant φ ≤ √α / θ :=
  csInf_le ⟨0, by rintro _ ⟨α, θ, -, hθ, -, rfl⟩; positivity⟩ ⟨α, θ, hα, hθ, h, rfl⟩

/-- Shannon's limit: a table of `λ / C(θ)` bits is just large enough. -/
theorem spherePacking_zero (hθ : 0 < θ) : SpherePacking 0 (capacity (flipRate θ))⁻¹ (flipRate θ) :=
  ⟨_, le_rfl, flipRate_lt_half θ, (inv_mul_cancel₀ (capacity_pos hθ).ne').ge, by simp [binaryKL_self]⟩

theorem count_eq (θ : ℝ) : count θ = √(capacity (flipRate θ))⁻¹ / θ := by
  rw [count, sqrt_inv]
  ring

end Count
open Count

theorem matches_count : MatchesCount := by
  refine ⟨?_, fun x hx => le_csInf ⟨_, _, 1, inv_pos.2 (capacity_pos one_pos), one_pos, spherePacking_zero one_pos, rfl⟩ ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact count_eq θ ▸ Count.sizeConstant_le (inv_pos.2 (Count.capacity_pos hθ)) hθ (spherePacking_zero hθ)
  · rintro _ ⟨α, θ, hα, hθ, ⟨p', le, half, rate, -⟩, rfl⟩
    refine (hx ⟨θ, hθ, count_eq θ⟩).trans (div_le_div_of_nonneg_right (sqrt_le_sqrt ?_) hθ.le)
    exact (inv_le_iff_one_le_mul₀ (Count.capacity_pos hθ)).2
      (rate.trans (mul_le_mul_of_nonneg_left (Count.capacity_anti (Count.flipRate_pos hθ).le le half.le) hα.le))

namespace Count

/-! ## Weaker bits need a larger table -/

/-- The flip probability `p`, after the bias has been multiplied by `ρ`. -/
def weaken (ρ p : ℝ) : ℝ := (1 - ρ * (1 - 2 * p)) / 2

private theorem hasDerivAt_binaryKL (q0 : 0 < q) (q1 : q < 1) (p0 : 0 < p) (p1 : p < 1) :
    HasDerivAt (binaryKL q) ((p - q) / (p * (1 - p))) p := by
  have := sub_pos.2 p1
  have := sub_pos.2 q1
  unfold binaryKL
  differentiate
  field_simp
  ring

theorem binaryKL_weaken_le (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (p0 : 0 < p) (le : p ≤ q) (half : q ≤ 1 / 2) :
    binaryKL (weaken ρ q) (weaken ρ p) ≤ ρ ^ 2 * binaryKL q p := by
  have between {x : ℝ} (hx : x ≤ q) : x ≤ weaken ρ x ∧ weaken ρ x ≤ 1 / 2 := by
    unfold weaken
    constructor <;> nlinarith
  have := le_of_hasDerivAt_nonneg (f := fun x => binaryKL (weaken ρ q) (weaken ρ x) - ρ ^ 2 * binaryKL q x)
    (f' := fun x => ρ ^ 2 * (q - x) * ((x * (1 - x))⁻¹ - (weaken ρ x * (1 - weaken ρ x))⁻¹)) le
    (fun x ⟨lo, hi⟩ => ?_) fun x ⟨lo, hi⟩ => ?_
  · simpa [binaryKL_self] using this
  · have inner : HasDerivAt (weaken ρ) ρ x := by
      unfold weaken
      differentiate
      ring
    obtain ⟨_, _⟩ := between hi
    obtain ⟨_, _⟩ := between le_rfl
    refine (((hasDerivAt_binaryKL (q := weaken ρ q) (p := weaken ρ x) ?_ ?_ ?_ ?_).comp x inner).sub
      ((hasDerivAt_binaryKL (q := q) (p := x) ?_ ?_ ?_ ?_).const_mul (ρ ^ 2))).congr_deriv ?_
    any_goals linarith
    rw [show weaken ρ x - weaken ρ q = ρ * (x - q) by unfold weaken; ring]
    ring
  · obtain ⟨_, _⟩ := between hi.le
    exact mul_nonneg (mul_nonneg (sq_nonneg ρ) (by linarith))
      (sub_nonneg.2 (inv_anti₀ (mul_pos (by linarith) (by linarith)) (by nlinarith)))

theorem spherePacking_of_weaken (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 1) (p0 : 0 < p) (hα : 0 < α) (h : SpherePacking φ α (weaken ρ p)) :
    SpherePacking φ (α * ρ ^ 2) p := by
  obtain ⟨p', le, half, rate, exponent⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, weaken ρ q = p' := ⟨weaken ρ⁻¹ p', by unfold weaken; field_simp; ring⟩
  replace le : p ≤ q := by unfold weaken at le; nlinarith
  replace half : q < 1 / 2 := by unfold weaken at half; nlinarith
  refine ⟨q, le, half, rate.trans ?_, exponent.trans ?_⟩ <;> rw [mul_assoc] <;> refine mul_le_mul_of_nonneg_left ?_ hα.le
  · have := one_sub_binaryEntropy_mul_le (ρ := ρ) (δ := 1 - 2 * q) (abs_le.2 ⟨by linarith, ρ1⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rwa [show (1 - (1 - 2 * q)) / 2 = q by ring] at this
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (binaryKL_weaken_le ρ0 ρ1 p0 le half.le) (log_pos one_lt_two).le

/-! ## A ladder of overlaps -/

/-- The radius `q` shows that `A λ` bits are too few: a larger decoding radius leaves too little capacity, and a smaller one is
exceeded too often. -/
def TooFew (φ A p q : ℝ) : Prop :=
  0 < q ∧ A * capacity q < 1 ∧ (q ≤ p ∨ q ≤ 1 ∧ A * (binaryKL q p / log 2) < φ)

theorem TooFew.le {A : ℝ} (few : TooFew φ A p q) (h : SpherePacking φ α p) (hα : 0 < α) (p0 : 0 < p) : A ≤ α := by
  obtain ⟨p', le, half, rate, exponent⟩ := h
  obtain ⟨q0, small, often⟩ := few
  by_contra! lt
  have grow {x y : ℝ} (x0 : 0 ≤ x) (le : x ≤ y) : α * x ≤ A * y := mul_le_mul lt.le le x0 (hα.trans lt).le
  rcases le_or_gt q p' with larger | smaller
  · linarith [grow (pos_of_mul_pos_right (one_pos.trans_le rate) hα.le).le (capacity_anti q0.le larger half.le)]
  · obtain ⟨q1, often⟩ := often.resolve_left (by linarith)
    have p'0 := p0.trans_le le
    have mono : binaryKL p' p ≤ binaryKL q p := by
      linarith [binaryKL_add_binaryKL_le p0 (by linarith) p'0 (by linarith) (.inl ⟨le, smaller.le⟩),
        binaryKL_nonneg q0.le q1 p'0 (by linarith)]
    have ln := (log_pos one_lt_two).le
    linarith [grow (div_nonneg (binaryKL_nonneg p'0.le (by linarith) p0 (by linarith)) ln) (div_le_div_of_nonneg_right mono ln)]

/-- The size is at least `γ` at all overlaps up to `b`. At `b = 1/2`, where `θ e^(-2θ)` peaks, this covers all overlaps. -/
def AtLeastUpTo (φ γ b : ℝ) : Prop :=
  ∀ α θ, 0 < α → 0 < θ → SpherePacking φ α (flipRate θ) → min θ (1 / 2) ≤ b → γ * θ ≤ √α

/-- The table has at least `λ` bits, which settles the small overlaps. -/
theorem atLeastUpTo_start (γ0 : 0 ≤ γ) (half : a < 1 / 2) (h : γ * a ≤ 1) : AtLeastUpTo φ γ a := by
  rintro α θ hα hθ ⟨p', le, lt, rate, -⟩ small
  have entropy := binaryEntropy_nonneg ((flipRate_pos hθ).le.trans le) (by linarith)
  have : 1 ≤ √α := le_sqrt_of_sq_le (by unfold capacity at rate; nlinarith)
  linarith [mul_le_mul_of_nonneg_left ((min_le_iff.1 small).resolve_right half.not_ge) γ0]

theorem AtLeastUpTo.step (h : AtLeastUpTo φ γ a) (γ0 : 0 ≤ γ) (a0 : 0 < a) (half : b ≤ 1 / 2)
    (few : TooFew φ ((γ * b * exp (2 * (a - b))) ^ 2) (flipRate a) q) : AtLeastUpTo φ γ b := by
  intro α θ hα hθ packing small
  rcases le_total θ a with le | le
  · exact h α θ hα hθ packing ((min_le_left _ _).trans le)
  have weaker : flipRate θ = weaken (exp (2 * (a - θ))) (flipRate a) := by
    rw [flipRate, flipRate, weaken, show -2 * θ = 2 * (a - θ) + -2 * a by ring, exp_add]
    ring
  have table := le_sqrt_of_sq_le (few.le
    (spherePacking_of_weaken (exp_pos _) (exp_le_one_iff.2 (by linarith)) (flipRate_pos a0) hα (weaker ▸ packing))
    (by positivity) (flipRate_pos a0))
  rw [sqrt_mul hα.le, sqrt_sq (exp_pos _).le, show 2 * (a - b) = 2 * (θ - b) + 2 * (a - θ) by ring, exp_add, ← mul_assoc] at table
  have peak : θ ≤ b * exp (2 * (θ - b)) := by
    have tangent := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * (θ - b))) ((lt_min hθ one_half_pos).le.trans small)
    rcases min_le_iff.1 small with below | top
    · linarith [mul_nonneg (sub_nonneg.2 below) (sub_nonneg.2 half)]
    · rw [half.antisymm top] at tangent ⊢
      linarith
  linarith [le_of_mul_le_mul_right table (exp_pos _), mul_le_mul_of_nonneg_left peak γ0]

/-- Each rung `(q, b)` gives a radius for the present overlap `a`, and the next overlap `b`. The ladder ends at `1/2`. -/
def Ladder (φ γ : ℝ) : ℝ → List (ℝ × ℝ) → Prop
  | a, [] => 1 / 2 ≤ a
  | a, (q, b) :: rest => 0 < a ∧ b ≤ 1 / 2 ∧ TooFew φ ((γ * b * exp (2 * (a - b))) ^ 2) (flipRate a) q ∧ Ladder φ γ b rest

theorem AtLeastUpTo.climb {rungs : List (ℝ × ℝ)} (h : AtLeastUpTo φ γ a) (γ0 : 0 ≤ γ) (ladder : Ladder φ γ a rungs)
    (hα : 0 < α) (hθ : 0 < θ) (packing : SpherePacking φ α (flipRate θ)) : γ ≤ √α / θ := by
  induction rungs generalizing a with
  | nil => exact (le_div_iff₀ hθ).2 (h α θ hα hθ packing ((min_le_right _ _).trans ladder))
  | cons _ _ ih => exact ih (h.step γ0 ladder.1 ladder.2.1 ladder.2.2.1) ladder.2.2.2

/-- A choice of parameters `α, θ, p'` bounds `c(φ)` from above, and a ladder from `a` bounds it from below by `γ`. -/
theorem sizeConstant_mem {lo hi : ℝ} (α θ p' γ a : ℝ) (rungs : List (ℝ × ℝ))
    (upper : 0 < α ∧ 0 < θ ∧ √α / θ < hi ∧
      flipRate θ ≤ p' ∧ p' < 1 / 2 ∧ 1 ≤ α * capacity p' ∧ φ ≤ α * (binaryKL p' (flipRate θ) / log 2))
    (lower : lo < γ ∧ 0 ≤ γ ∧ a < 1 / 2 ∧ γ * a ≤ 1 ∧ Ladder φ γ a rungs) : sizeConstant φ ∈ Ioo lo hi := by
  obtain ⟨hα, hθ, lt, packing⟩ := upper
  obtain ⟨gt, γ0, half, start, ladder⟩ := lower
  refine ⟨gt.trans_le (le_csInf ⟨_, α, θ, hα, hθ, ⟨p', packing⟩, rfl⟩ ?_), (sizeConstant_le hα hθ ⟨p', packing⟩).trans_lt lt⟩
  rintro _ ⟨α, θ, hα, hθ, packing, rfl⟩
  exact (atLeastUpTo_start γ0 half start).climb γ0 ladder hα hθ packing

/-- Checks a conjunction of inequalities between explicit numbers, by interval arithmetic in the kernel. -/
local macro "check_numbers" : tactic =>
  `(tactic| ((try simp only [Ladder, TooFew]); repeat' first
    | apply And.intro | numerical 48 | (apply Or.inl; numerical 48) | apply Or.inr | (norm_num; done)))

theorem sizeConstant_zero : sizeConstant 0 ∈ Ioo 6.32 6.33 := by
  apply sizeConstant_mem 9.49 0.487 0.31122 6.3201 0.15
    [(0.12959, 0.365), (0.259045, 0.438), (0.291777, 0.464), (0.302328, 0.478), (0.307786, 0.489), (0.311968, 0.5)]
  all_goals check_numbers

theorem sizeConstant_half : sizeConstant (1 / 2) ∈ Ioo 10.64 10.65 := by
  apply sizeConstant_mem 25.26 0.472 0.38338 10.6401 0.09
    [(0.216463, 0.273), (0.320585, 0.37), (0.355133, 0.414), (0.36817, 0.435), (0.373917, 0.447), (0.377075, 0.455),
      (0.379131, 0.46), (0.380397, 0.464), (0.381399, 0.468), (0.382391, 0.472), (0.383375, 0.476), (0.384349, 0.481),
      (0.385555, 0.493), (0.388392, 0.5)]
  all_goals check_numbers

theorem sizeConstant_one : sizeConstant 1 ∈ Ioo 12.44 12.45 := by
  apply sizeConstant_mem 34.06 0.469 0.39945 12.44001 0.08
    [(0.24382, 0.2569), (0.339593, 0.3578), (0.372266, 0.4045), (0.384606, 0.4273), (0.390122, 0.4397), (0.392994, 0.4471),
      (0.394668, 0.452), (0.39576, 0.4554), (0.39651, 0.4579), (0.397058, 0.4599), (0.397494, 0.4615), (0.397841, 0.4628),
      (0.398122, 0.4639), (0.398359, 0.4649), (0.398574, 0.4658), (0.398768, 0.4666), (0.398939, 0.4674), (0.39911, 0.4681),
      (0.399259, 0.4688), (0.399408, 0.4695), (0.399557, 0.4702), (0.399706, 0.471), (0.399875, 0.4718), (0.400045, 0.4727),
      (0.400235, 0.4737), (0.400445, 0.4749), (0.400698, 0.4765), (0.401033, 0.4786), (0.40147, 0.4817), (0.402113, 0.4879),
      (0.403384, 0.5)]
  all_goals check_numbers

end Count

theorem constants : Constants := ⟨sizeConstant_zero, sizeConstant_half, sizeConstant_one⟩

end AlekhnovichSize
