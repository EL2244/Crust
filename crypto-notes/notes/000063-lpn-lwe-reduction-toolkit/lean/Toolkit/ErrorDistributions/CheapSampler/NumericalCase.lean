import Toolkit.ErrorDistributions.CheapSampler.Tables
/-!
# The weights for the numerical case

They are the paper's: one shift for the cut Gaussian, and three for the binomial distribution. The hypotheses of the theorem
and the size of its bound come down to inequalities between rational numbers, which Lean's kernel evaluates.
-/
namespace Toolkit.CheapSampler
noncomputable section
open Law Finset

section
variable {R : Type} [CommRing R] [Fintype R]

/-- The mass of the remainder is bounded through tests with values in `[-1, 1]`. -/
theorem remainder_le_of_tests {ψ ψ' : Law R} {μ : R → ℝ} {β : ℝ}
    (tests : ∀ F : R → ℝ, (∀ x, |F x| ≤ 1) → ψ'.ex F - ∑ t, μ t * ψ.ex (fun x => F (x + t)) ≤ β) :
    ∑ x, |ψ'.mass x - ∑ t, μ t * ψ.mass (x - t)| ≤ β := by
  have sign (r : ℝ) : ∃ s : ℝ, |s| ≤ 1 ∧ |r| = r * s := by
    rcases abs_choice r with h | h
    exacts [⟨1, by simp, by rw [h, mul_one]⟩, ⟨-1, by simp, by rw [h, mul_neg_one]⟩]
  choose F bounded absolute using fun x => sign (ψ'.mass x - ∑ t, μ t * ψ.mass (x - t))
  have shift (t) : (ψ.ex fun x => F (x + t)) = ∑ x, ψ.mass (x - t) * F x := by
    rw [ex_eq_sum_mass, ← Equiv.sum_comp (Equiv.addRight t) fun x => ψ.mass (x - t) * F x]; simp
  refine le_of_eq_of_le ?_ (tests F bounded)
  simp only [absolute, shift, sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
  rw [ex_eq_sum_mass, sum_comm]

open Classical in
/-- The weights `μ(0) = μ₀` and `μ(±1) = μ₁`. -/
def threeShifts (μ₀ μ₁ : ℝ) (t : R) : ℝ := (if t = 0 then μ₀ else 0) + (if t = 1 then μ₁ else 0) + if t = -1 then μ₁ else 0

theorem sum_threeShifts (μ₀ μ₁ : ℝ) (F : R → ℝ) : ∑ t, threeShifts μ₀ μ₁ t * F t = μ₀ * F 0 + μ₁ * F 1 + μ₁ * F (-1) := by
  classical
  simp [threeShifts, add_mul, sum_add_distrib]

theorem sum_abs_threeShifts {μ₀ μ₁ : ℝ} (h₀ : 0 ≤ μ₀) (h₁ : 0 ≤ μ₁) : ∑ t : R, |threeShifts μ₀ μ₁ t| = μ₀ + 2 * μ₁ := by
  have nonneg (t : R) : |threeShifts μ₀ μ₁ t| = threeShifts μ₀ μ₁ t * 1 := by
    rw [mul_one, abs_of_nonneg]; unfold threeShifts; split_ifs <;> linarith
  simp only [nonneg, sum_threeShifts]; ring

end

/-- The mass of what is left of `p` after subtracting those three shifts of the Gaussian on `[-46, 46]`. -/
def remainderMass (p : ℤ → ℚ) (μ₀ μ₁ : ℚ) : ℚ :=
  ∑ x ∈ Icc (-47) 47, |p x - (μ₀ * gaussianTable 46 x + μ₁ * gaussianTable 46 (x - 1) + μ₁ * gaussianTable 46 (x + 1))|

/-- The remainder is hardly larger for the Gaussian on all the integers. -/
theorem remainder_le {p : ℤ → ℚ} {ψ' : Law ℤ} (table : Tabulates p ψ') {ψ : Law (ZMod (2 ^ 16))} (source : TrueGaussian ψ)
    {μ₀ μ₁ : ℚ} (h₀ : (0 : ℝ) ≤ μ₀) (h₁ : (0 : ℝ) ≤ μ₁) :
    ∑ x, |(inRing _ ψ').mass x - ∑ t, threeShifts μ₀ μ₁ t * ψ.mass (x - t)|
      ≤ remainderMass p μ₀ μ₁ + (μ₀ + 2 * μ₁) * 2⁻¹ ^ 44 := by
  refine remainder_le_of_tests fun F bounded => ?_
  let cut (t : ℤ) := (gaussian 46).ex fun x => F (x + t : ℤ)
  have close (t : ℤ) : cut t - 2⁻¹ ^ 44 ≤ ψ.ex fun x => F (x + t) := by
    simp only [cut, Int.cast_add]
    rcases source with same | same <;> rw [same]
    · have near := wholeGaussian_close fun x : ZMod (2 ^ 16) => bounded (x + Int.cast t)
      linarith [(abs_le.1 near).1]
    · rw [inRing, ex_map]; exact sub_le_self _ (by positivity)
  have computed : (ψ'.ex fun x => F x) - (μ₀ * cut 0 + μ₁ * cut 1 + μ₁ * cut (-1)) ≤ remainderMass p μ₀ μ₁ := by
    have shift (t small) := (gaussian_tabulates 46 le_rfl).ex_shift t small fun x => F x
    have target := table.ex_shift 0 (by decide) fun x => F x
    simp only [add_zero] at target
    simp only [cut]
    rw [target, shift 0 (by decide), shift 1 (by decide), shift (-1) (by decide), remainderMass]
    simp only [sub_zero, sub_neg_eq_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    push_cast
    refine sum_le_sum fun x _ => le_trans ?_ (mul_le_of_le_one_right (abs_nonneg _) (bounded x))
    rw [← abs_mul]
    exact le_of_eq_of_le (by ring) (le_abs_self _)
  have at₀ := mul_le_mul_of_nonneg_left (close 0) h₀
  have up := mul_le_mul_of_nonneg_left (close 1) h₁
  have down := mul_le_mul_of_nonneg_left (close (-1)) h₁
  simp only [Int.cast_zero, Int.cast_neg, Int.cast_one] at at₀ up down
  rw [sum_threeShifts, inRing, ex_map]
  linarith

/-- With 2048 samples and 1024 unknowns, the theorem applies to `ψ` and `ψ'` with `J` more unknowns, and its bound is at most
`factor * ε + 2 ^ -128`. -/
def Suits (ψ ψ' : Law (ZMod (2 ^ 16))) (J : ℕ) (factor : ℝ) : Prop :=
  ∃ (μ : ZMod (2 ^ 16) → ℝ) (β L θ : ℝ), ∑ x, |ψ'.mass x - ∑ t, μ t * ψ.mass (x - t)| ≤ β ∧ ∑ t, |μ t| + β ≤ L ∧ 1 ≤ θ ∧
    ∀ ε, 0 ≤ ε → L ^ 2048 * (ε + 2 * J * nonUnits (ZMod (2 ^ 16)) ^ (1024 - J + 1)) + (L + β * (θ - 1)) ^ 2048 / θ ^ (J + 1)
      ≤ factor * ε + 2⁻¹ ^ 128

/-- The term for the error-free samples is tiny, since half of the residues are units. -/
theorem errorFree_term_le {J : ℕ} (few : J ≤ 400) : 2 * J * nonUnits (ZMod (2 ^ 16)) ^ (1024 - J + 1) ≤ 2⁻¹ ^ 131 := by
  have half := (residue_zmod (q := 2 ^ 16) Nat.prime_two 15 rfl).pr_nonunit
  have power : nonUnits (ZMod (2 ^ 16)) ^ (1024 - J + 1) ≤ 2⁻¹ ^ 150 :=
    (pow_le_pow_left₀ (pr_nonneg _ _) half _).trans (half_pow_le (by omega))
  have count : 2 * (J : ℝ) ≤ 800 := by exact_mod_cast Nat.mul_le_mul_left 2 few
  exact (mul_le_mul count power (pow_nonneg (pr_nonneg _ _) _) (by norm_num)).trans (by norm_num)

/-- It remains to check inequalities between rational numbers. -/
theorem suits_of_numbers {p : ℤ → ℚ} {ψ' : Law ℤ} (table : Tabulates p ψ') {ψ : Law (ZMod (2 ^ 16))}
    (source : TrueGaussian ψ) (μ₀ μ₁ β θ factor : ℚ) (J : ℕ)
    (numbers : let L := μ₀ + 2 * μ₁ + β
      0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 1 ≤ θ ∧ J ≤ 400 ∧ factor ≤ 4 ∧ remainderMass p μ₀ μ₁ + (μ₀ + 2 * μ₁) * 2⁻¹ ^ 44 ≤ β ∧
      L ^ 2048 ≤ factor ∧ (L + β * (θ - 1)) ^ 2048 / θ ^ (J + 1) ≤ 2⁻¹ ^ 129) :
    Suits ψ (inRing _ ψ') J factor := by
  unfold Suits
  generalize 2048 = m at numbers ⊢
  simp only [← Rat.cast_le (K := ℝ)] at numbers
  push_cast at numbers
  obtain ⟨h₀, h₁, hθ, few, four, remainder, power, tail⟩ := numbers
  refine ⟨threeShifts μ₀ μ₁, β, μ₀ + 2 * μ₁ + β, θ, (remainder_le table source h₀ h₁).trans remainder,
    by rw [sum_abs_threeShifts h₀ h₁], hθ, fun ε ε0 => ?_⟩
  have errorFree := mul_le_mul (power.trans four) (errorFree_term_le few)
    (mul_nonneg (by positivity) (pow_nonneg (pr_nonneg _ _) _)) (by norm_num)
  rw [mul_add, add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right power ε0) ((add_le_add errorFree tail).trans (by norm_num))

variable {ψ : Law (ZMod (2 ^ 16))} (source : TrueGaussian ψ)
include source

/-- The Gaussian cut to `[-13, 13]` is nearly a multiple of the whole Gaussian. -/
theorem cut_gaussian_suits : Suits ψ (inRing _ (gaussian 13)) 18 1.14 := by
  rw [show (1.14 : ℝ) = (1.14 : ℚ) by norm_num]
  exact suits_of_numbers (gaussian_tabulates 13 (by decide)) source
    (μ₀ := 1 + 2⁻¹ ^ 15) (μ₁ := 0) (β := 0.00003052) (θ := 307) _ _ (by decide +kernel)

/-- The binomial distribution is nearly a combination of three shifts of the Gaussian. -/
theorem binomial_suits : Suits ψ (inRing _ (Bin 21)) 106 2.48 := by
  rw [show (2.48 : ℝ) = (2.48 : ℚ) by norm_num]
  exact suits_of_numbers (binomial_tabulates 21 (by decide)) source
    (μ₀ := 0.816947) (μ₁ := 0.086686) (β := 0.010124) (θ := 5) _ _ (by decide +kernel)

end
end Toolkit.CheapSampler
