import Shared.Algebra.MvPolynomial.Basic

/-!
# The order to which a polynomial vanishes at zero

Variable `j` has the cost `a j`, and the order of a polynomial is the least total cost of one of its monomials. It is enough
to look at *lowest* monomials, those that no other monomial of the polynomial divides. A factor with constant term `1` does
not disturb them.
-/

noncomputable section
namespace AaronsonAmbainis.Determinant
open Finset MvPolynomial

variable {ι J : Type} {P G : MvPolynomial ι ℝ} {ν : ι →₀ ℕ}

/-! ## Lowest monomials -/

/-- The monomial with exponents `ν` occurs in `P`, and none of its proper divisors does. -/
abbrev IsLowestMonomial (P : MvPolynomial ι ℝ) (ν : ι →₀ ℕ) : Prop := Minimal (· ∈ P.support) ν

theorem mem_support_mul_of_lowest (lowest : IsLowestMonomial P ν) (hG : constantCoeff G = 1) : ν ∈ (P * G).support := by
  classical
  rw [constantCoeff_eq] at hG
  rw [mem_support_iff, coeff_mul, sum_eq_single_of_mem (ν, 0) (by simp), hG, mul_one]
  · exact mem_support_iff.1 lowest.1
  · rintro ⟨α, β⟩ sum_eq ne
    have sum_eq : α + β = ν := by simpa using sum_eq
    have le : α ≤ ν := sum_eq ▸ le_self_add
    refine mul_eq_zero_of_left (notMem_support_iff.1 fun mem => ne ?_) _
    obtain rfl : α = ν := le_antisymm le (lowest.2 mem le)
    simpa using sum_eq

theorem mem_support_of_lowest_mul (lowest : IsLowestMonomial (P * G) ν) (hG : constantCoeff G = 1) : ν ∈ P.support := by
  obtain ⟨α, mem, β, -, sum_eq⟩ := exists_add_of_mem_support_mul lowest.1
  obtain ⟨γ, le, lowest_γ⟩ := P.support.exists_le_minimal mem
  have le : γ ≤ ν := le.trans (sum_eq ▸ le_self_add)
  exact le_antisymm le (lowest.2 (mem_support_mul_of_lowest lowest_γ hG) le) ▸ lowest_γ.1

/-! ## The weighted order -/

variable {a : ι → ℝ} {κ : ℝ}

/-- The polynomials in which every monomial costs at least `κ`. -/
def orderAtLeast (a : ι → ℝ) (κ : ℝ) : Submodule ℝ (MvPolynomial ι ℝ) := restrictSupport ℝ {ν | κ ≤ ν.weight a}

/-- Orders add up under multiplication. -/
instance : SetLike.GradedMonoid (orderAtLeast a) where
  one_mem := (monomial_mem_restrictSupport ℝ).2 (.inl (by simp))
  mul_mem κ κ' P G hP hG ν mem := by
    obtain ⟨α, hα, β, hβ, rfl⟩ := exists_add_of_mem_support_mul mem
    rw [Set.mem_ofPred_eq, map_add]
    exact add_le_add (hP hα) (hG hβ)

/-- A multiple of the variables in `S` has order at least their total cost. -/
theorem mem_orderAtLeast_of_dvd (nonneg : ∀ j, 0 ≤ a j) {S : Finset ι} (cost : κ ≤ ∑ j ∈ S, a j)
    (dvd : (∏ j ∈ S, X j) ∣ P) : P ∈ orderAtLeast a κ := by
  obtain ⟨G, rfl⟩ := dvd
  have factors : ∏ j ∈ S, X j ∈ orderAtLeast a (∑ j ∈ S, a j) :=
    SetLike.prod_mem_graded _ _ _ fun j _ => (monomial_mem_restrictSupport ℝ).2 (.inl (by simp [Finsupp.weight_single]))
  have rest : G ∈ orderAtLeast a (κ - ∑ j ∈ S, a j) := fun ν _ =>
    (sub_nonpos.2 cost).trans (Finsupp.sum_nonneg' fun j => nsmul_nonneg (nonneg j) (ν j))
  simpa using SetLike.mul_mem_graded factors rest

/-- Each term of a determinant has one factor from each column. -/
theorem det_mem_orderAtLeast [Fintype J] [DecidableEq J] {κ : J → ℝ} {M : Matrix J J (MvPolynomial ι ℝ)}
    (h : ∀ u s, M u s ∈ orderAtLeast a (κ s)) : M.det ∈ orderAtLeast a (∑ s, κ s) := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => Submodule.smul_of_tower_mem _ _ (SetLike.prod_mem_graded _ _ _ fun s _ => h (σ s) s)

end AaronsonAmbainis.Determinant
