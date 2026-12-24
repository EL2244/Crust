import DecodingToLWE.Gaussians.Theta
import Shared.Probability.Distance
import Shared.Probability.Uniform

/-! # Randomized rounding modulo q

The paper's ⌊c⌉_σ is an integer drawn from the Gaussian of width σ around the real number c. We only ever need it modulo q,
where it is a law on a finite set. The discrete Gaussian modulo q is the case c = 0. -/

noncomputable section
namespace DecodingToLWE
open Real
variable {q : ℕ} [NeZero q] {σ : ℝ}

/-- **Randomized rounding** of `c` with width `σ`, modulo `q`. -/
def roundMod (q : ℕ) (σ c : ℝ) : Law (ZMod q) := lawMod q fun k => gaussianWeight σ (k - c) / theta σ c

theorem roundMod_zero (q : ℕ) (σ : ℝ) : roundMod q σ 0 = discreteGaussianMod q σ := by
  simp only [roundMod, theta, sub_zero]; rfl

/-- A mean modulo `q` is a weighted sum over the integers. -/
theorem hasSum_roundMod (hσ : 0 < σ) (c : ℝ) (f : ZMod q → ℝ) :
    HasSum (fun k : ℤ => gaussianWeight σ (k - c) * f k) (theta σ c * (roundMod q σ c).ex f) :=
  have pos := theta_pos hσ c
  ((hasSum_lawMod (NeZero.pos q) (fun _ => (div_pos (gaussianWeight_pos _ _) pos).le)
    (((hasSum_theta hσ c).div_const _).congr_value (div_self pos.ne')) f).mul_left _).congr_fun fun k => by
      rw [← mul_assoc, mul_div_cancel₀ _ pos.ne']

/-- The mass of a residue is proportional to the weight of the integers in its class. -/
theorem theta_mul_mass_roundMod (hσ : 0 < σ) (c : ℝ) (x : ZMod q) :
    theta σ c * (roundMod q σ c).mass x = ∑' k : ℤ, gaussianWeight σ ((x.val + q * k : ℤ) - c) := by
  have injective : Function.Injective fun k : ℤ => x.val + q * k := fun _ _ h =>
    mul_left_cancel₀ (Int.natCast_ne_zero.2 (NeZero.ne q)) (add_left_cancel h)
  have sum := (injective.hasSum_iff fun z other => ?_).2 (hasSum_roundMod hσ c fun y => if y = x then 1 else 0)
  · rw [Law.mass, Law.pr_eq]
    exact (sum.congr_fun fun k => by simp).tsum_eq.symm
  · refine mul_eq_zero_of_right _ (ite_eq_right fun same => other ⟨z / q, ?_⟩)
    show (x.val : ℤ) + q * (z / q) = z
    rw [← same, ZMod.val_intCast, Int.emod_add_mul_ediv]

/-- Moving the centre by an integer moves the result by that integer. -/
theorem roundMod_int_add (hσ : 0 < σ) (z : ℤ) (c : ℝ) : roundMod q σ (z + c) = (roundMod q σ c).map ((z : ZMod q) + ·) := by
  have same (f : ZMod q → ℝ) : theta σ (z + c) * (roundMod q σ (z + c)).ex f =
      theta σ c * (roundMod q σ c).ex fun x => f (z + x) :=
    ((Equiv.addLeft z).hasSum_iff.2 (hasSum_roundMod hσ (z + c) f)).unique <|
      (hasSum_roundMod hσ c fun x : ZMod q => f (z + x)).congr_fun fun k => by
        show gaussianWeight σ ((z + k : ℤ) - (z + c)) * f (z + k : ℤ) = _
        rw [Int.cast_add, Int.cast_add, add_sub_add_left_eq_sub]
  have total : theta σ (z + c) = theta σ c := by simpa using same fun _ => 1
  exact Law.ext' fun f => mul_left_cancel₀ (theta_pos hσ c).ne' (by simpa only [total, Law.ex_map] using same f)

/-! ## Laws that are nearly proportional -/

/-- `x` is at most `y`, and smaller by no more than the factor 1 - ε. -/
def JustBelow (ε x y : ℝ) : Prop := (1 - ε) * y ≤ x ∧ x ≤ y

/-- Smoothing, in these terms. -/
theorem theta_mul_justBelow {T m : ℝ} (hT : 1 ≤ T) (hσ : T ≤ σ) (c : ℝ) (hm : 0 ≤ m) :
    JustBelow (exp (-T ^ 2)) (theta σ c * m) (theta σ 0 * m) :=
  ⟨(mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (le_theta hT hσ c) hm),
    mul_le_mul_of_nonneg_right (theta_le (by linarith) c) hm⟩

theorem JustBelow.sum {ι : Type} {ε x y : ℝ} {f g : ι → ℝ} (hf : HasSum f x) (hg : HasSum g y)
    (h : ∀ i, JustBelow ε (f i) (g i)) : JustBelow ε x y :=
  ⟨hasSum_le (fun i => (h i).1) (hg.mul_left _) hf, hasSum_le (fun i => (h i).2) hf hg⟩

/-- Two laws are close if both are proportional to the same weights, up to a factor 1 - ε. -/
theorem close_of_proportional {α : Type} [Fintype α] {μ ν : Law α} {ε A B : ℝ} (hε : ε ≤ 1) (hA : 0 < A)
    (h : ∀ x, ∃ weight, JustBelow ε weight (A * μ.mass x) ∧ JustBelow ε weight (B * ν.mass x)) : Close (2 * ε) μ ν := by
  classical
  choose weight hμ hν using h
  have constants : (1 - ε) * A ≤ B := by
    simpa only [← Finset.mul_sum, Law.sum_mass, mul_one] using
      Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (hμ x).1.trans (hν x).2
  refine (close_of_pr_le fun E => ?_).symm
  have event : (1 - ε) * (B * ν.pr E) ≤ A * μ.pr E := by
    rw [Law.pr_eq_sum, Law.pr_eq_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => (hν x).1.trans (hμ x).2
  have : (1 - ε) ^ 2 * ν.pr E ≤ μ.pr E := le_of_mul_le_mul_left
    (by linarith [mul_le_mul_of_nonneg_right constants (mul_nonneg (sub_nonneg.2 hε) (ν.pr_nonneg E))]) hA
  have nonneg : (1 - ε) * A ≤ A := by
    simpa only [← Finset.mul_sum, Law.sum_mass, mul_one] using
      Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (hμ x).1.trans (hμ x).2
  have ε0 : 0 ≤ ε := by nlinarith
  linarith [mul_nonneg (sq_nonneg ε) (ν.pr_nonneg E), mul_le_mul_of_nonneg_left (ν.pr_le_one E) ε0]

theorem exp_neg_sq_le_one (T : ℝ) : exp (-T ^ 2) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg T))

end DecodingToLWE
