import CipherToDecoding.Cycle.Defs
import CipherToDecoding.Programs.Weights
import Shared.Probability.Part

/-!
# The matrix of a cycle has a sparse solution

Step 4 of Proposition 11.1. The matrix has one block of columns for each mask. The block is the matrix `Z_κ` of the
mask's key on its batch, and the combination of features that the cycle prescribes is added to the mask. The noisy
equation turns a combination of the columns of a block into features. So if the cycle closes, a few columns add up to
zero.
-/

noncomputable section
namespace CipherToDecoding.Cycle
open Complexity Fintype Kronecker Matrix

variable {Key F Text R Group Mon : Type} [Fintype F] [Bits Text] (C : Cycle Key F Text)
  (Γ : Group → F → F2) (unit : Mon → F2) (Z : Key → Group → Mon → F2) (Φ : Matrix Key F F2) (text : Text)

/-- The matrix `H₀`. There is a group `X (r, q)` for each row `r` and each carried value `q`. -/
def matrix (X : R × C.Carried → Group) : Matrix R ((Key × C.Carried) × Mon) F2 := .of fun r i =>
  Z i.1.1 (X (r, i.1.2)) i.2 + (C.cancel Φ text i.1 ⬝ᵥ fun f => Γ (X (r, f.2)) f.1) * unit i.2

variable [Fintype Key] [Fintype Mon] {ψ : Key → Mon → F2} {S : Key × C.Carried → F2}

/-- The solution takes the combination `ψ` of the columns in each selected block. -/
theorem solution_dotProduct (g : (Key × C.Carried) × Mon → F2) :
    (fun i => S i.1 * ψ i.1.1 i.2) ⬝ᵥ g = ∑ i, S i * ((fun m => g (i, m)) ⬝ᵥ ψ i.1) := by
  simp only [dotProduct, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- **A few columns add up to zero** if the noisy equation holds for all the selected masks. -/
theorem matrix_mulVec (X : R × C.Carried → Group) (unit_ψ : ∀ k, unit ⬝ᵥ ψ k = 1)
    (cancels : S ᵥ* (Φ ⊗ₖ (1 : Matrix C.Carried C.Carried F2) + C.cancel Φ text) = 0)
    (holds : ∀ i, S i ≠ 0 → ∀ r, Z i.1 (X (r, i.2)) ⬝ᵥ ψ i.1 = Γ (X (r, i.2)) ⬝ᵥ Φ i.1) :
    (C.matrix Γ unit Z Φ text X *ᵥ fun i => S i.1 * ψ i.1.1 i.2) = 0 := by
  funext r
  let G (f : F × C.Carried) : F2 := Γ (X (r, f.2)) f.1
  have block (i) : (fun m => C.matrix Γ unit Z Φ text X r (i, m)) =
      Z i.1 (X (r, i.2)) + (C.cancel Φ text *ᵥ G) i • unit := rfl
  have leftover (i) : ((Φ ⊗ₖ (1 : Matrix C.Carried C.Carried F2)) *ᵥ G) i = Γ (X (r, i.2)) ⬝ᵥ Φ i.1 := by
    rw [dotProduct_comm]
    simp [G, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  have zero : S ⬝ᵥ (Φ ⊗ₖ (1 : Matrix C.Carried C.Carried F2) + C.cancel Φ text) *ᵥ G = 0 := by
    rw [dotProduct_mulVec, cancels, zero_dotProduct]
  rw [Pi.zero_apply, ← zero, add_mulVec, mulVec, dotProduct_comm, solution_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases used : S i = 0
  · rw [used, zero_mul, zero_mul]
  · rw [block, add_dotProduct, smul_dotProduct, unit_ψ, smul_eq_mul, mul_one, holds i used, Pi.add_apply, leftover]

/-- Few masks are selected, so the noisy equation probably holds for all of them, in all rows. -/
theorem le_pr_kernel [Fintype R] [Finite Group] [Nonempty Group] {w : ℕ} {ε : ℝ} (closes : C.Closes Φ text w)
    (unit_ψ : ∀ k, unit ⬝ᵥ ψ k = 1) (nonneg : 0 ≤ ε)
    (rare : ∀ k, ((unif Group).pr fun X => Z k X ⬝ᵥ ψ k ≠ Γ X ⬝ᵥ Φ k) ≤ ε) :
    1 - w * (card R * ε) ≤ (unif (R × C.Carried → Group)).pr fun X => ∃ e, hammingNorm e ≤ w * card Mon ∧
      (e ⬝ᵥ fun i => C.one i.1 * unit i.2) = 1 ∧ C.matrix Γ unit Z Φ text X *ᵥ e = 0 := by
  obtain ⟨S, light, one, cancels⟩ := closes
  have error (i : Key × C.Carried) (r : R) := (pr_unif_comp (law_apply (K := fun _ : R × C.Carried => Group) (r, i.2))
    fun X : Group => Z i.1 X ⬝ᵥ ψ i.1 ≠ Γ X ⬝ᵥ Φ i.1).trans_le (rare i.1)
  have few : ((Finset.univ.filter (S · ≠ 0)).card : ℝ) ≤ w := Nat.cast_le.2 light
  have errors := (Law.pr_exists_mem_le_card_mul _ (Finset.univ.filter (S · ≠ 0)) fun i _ =>
    Law.pr_exists_le_card_mul_const _ (error i)).trans (mul_le_mul_of_nonneg_right few (by positivity))
  refine (sub_le_sub_left errors 1).trans ?_
  rw [← Law.pr_not]
  refine Law.pr_mono _ fun X holds => ⟨fun i => S i.1 * ψ i.1.1 i.2, ?_, ?_, ?_⟩
  · exact Weight.tensor_le (a := S) (b := fun i => ψ i.1) light fun _ => hammingNorm_le_card_fintype
  · rw [solution_dotProduct, ← one, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun m => C.one i * unit m) = C.one i • unit from rfl, smul_dotProduct, unit_ψ, smul_eq_mul, mul_one]
  · exact C.matrix_mulVec Γ unit Z Φ text X unit_ψ cancels fun i used r =>
      not_not.1 fun fails => holds ⟨i, by simpa using used, r, fails⟩

end CipherToDecoding.Cycle
