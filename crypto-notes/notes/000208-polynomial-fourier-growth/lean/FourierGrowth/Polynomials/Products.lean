import FourierGrowth.NoisyNorm
import Shared.Probability.Fourier.ComplexMean
/-!
# A bounded norm is at most 1

Multiplying functions of disjoint variables multiplies their norms. So if the norm is bounded on a class that is closed
under such products, it is at most 1 there. The paper uses this twice: in the footnote on the Boolean radius, and in
Lemma 6.2. The second use needs functions with complex values.
-/
noncomputable section
namespace FourierGrowth
open Finset Cube

variable {ι κ : Type} [Fintype ι] [Fintype κ] {ρ : ℝ}

/-- A Fourier coefficient of a complex function. -/
def complexCoeff (g : (ι → Bool) → ℂ) (S : Finset ι) : ℂ := (unif (ι → Bool)).cex fun x => g x * chi S x

/-- The noisy norm of a complex function. -/
def complexNorm (ρ : ℝ) (g : (ι → Bool) → ℂ) : ℝ := ∑ S : Finset ι, ρ ^ S.card * ‖complexCoeff g S‖

theorem complexNorm_ofReal (F : (ι → Bool) → ℝ) : complexNorm ρ (fun x => F x) = noisyNorm ρ F := by
  simp only [complexNorm, noisyNorm, complexCoeff, coeff, ← Complex.ofReal_mul, Law.cex_ofReal, Complex.norm_real,
    Real.norm_eq_abs]

theorem complexNorm_const_mul (α : ℂ) (g : (ι → Bool) → ℂ) :
    complexNorm ρ (fun x => α * g x) = ‖α‖ * complexNorm ρ g := by
  simp only [complexNorm, complexCoeff, mul_assoc, Law.cex_const_mul, norm_mul, mul_sum, mul_left_comm ‖α‖]

theorem complexNorm_sum_le (hρ : 0 ≤ ρ) {J : Type} (s : Finset J) (g : J → (ι → Bool) → ℂ) :
    complexNorm ρ (fun x => ∑ j ∈ s, g j x) ≤ ∑ j ∈ s, complexNorm ρ (g j) := by
  simp only [complexNorm, complexCoeff, sum_mul, Law.cex_sum]
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hρ _)

theorem complexNorm_add_le (hρ : 0 ≤ ρ) (g g' : (ι → Bool) → ℂ) :
    complexNorm ρ (fun x => g x + g' x) ≤ complexNorm ρ g + complexNorm ρ g' := by
  simpa using complexNorm_sum_le hρ univ fun b : Bool => if b then g else g'

/-- The product of two functions of disjoint sets of variables. -/
def disjointProduct (g : (ι → Bool) → ℂ) (g' : (κ → Bool) → ℂ) (x : ι ⊕ κ → Bool) : ℂ :=
  (g fun i => x (.inl i)) * g' fun j => x (.inr j)

theorem complexCoeff_disjointProduct (g : (ι → Bool) → ℂ) (g' : (κ → Bool) → ℂ) (S : Finset ι) (T : Finset κ) :
    complexCoeff (disjointProduct g g') (S.disjSum T) = complexCoeff g S * complexCoeff g' T := by
  classical
  simp only [complexCoeff, cex_unif]
  rw [div_mul_div_comm, sum_mul_sum, ← Fintype.sum_prod_type', ← Nat.cast_mul, ← Fintype.card_prod,
    Fintype.card_congr (Equiv.sumArrowEquivProdArrow ι κ Bool)]
  congr 1
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool) _ _ fun x => ?_
  rw [chi, prod_disjSum, Complex.ofReal_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The norm is multiplicative on functions of disjoint sets of variables. -/
theorem complexNorm_disjointProduct (g : (ι → Bool) → ℂ) (g' : (κ → Bool) → ℂ) :
    complexNorm ρ (disjointProduct g g') = complexNorm ρ g * complexNorm ρ g' := by
  simp only [complexNorm]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective _ sumEquiv.symm.bijective _ _ fun S => ?_).symm
  rw [sumEquiv_symm_apply, complexCoeff_disjointProduct, card_disjSum, pow_add, norm_mul, mul_mul_mul_comm]

/-- If the norm is bounded on a class that contains, with each function, the product of two copies on disjoint
variables, then the norm is at most 1 on the class. -/
theorem complexNorm_le_one_of_bounded (Class : ∀ {ι : Type}, ((ι → Bool) → ℂ) → Prop) (B : ℝ)
    (closed : ∀ {ι : Type} (g : (ι → Bool) → ℂ), Class g → Class (disjointProduct g g))
    (bounded : ∀ {ι : Type} [Fintype ι] (g : (ι → Bool) → ℂ), Class g → complexNorm ρ g ≤ B)
    {g : (ι → Bool) → ℂ} (hg : Class g) : complexNorm ρ g ≤ 1 := by
  have powers (j : ℕ) : complexNorm ρ g ^ 2 ^ j ≤ B := by
    induction j generalizing ι with
    | zero => simpa using bounded g hg
    | succ j ih =>
      rw [pow_succ', pow_mul, sq, ← complexNorm_disjointProduct]
      exact ih (closed g hg)
  by_contra! large
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B large
  exact hj.not_ge ((pow_le_pow_right₀ large.le Nat.lt_two_pow_self.le).trans (powers j))

end FourierGrowth
