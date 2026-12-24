import Shared.LinearAlgebra.Tensors

/-!
# Tensors, their powers, and border rank

A tensor over the field with two elements is the set of its monomials. All the tensors of the appendix have the same
variables in their three directions, so a monomial is a function from the directions to the variables.

Border rank is submultiplicative, and comparing coefficients turns it into rank at a loss that is polynomial in the power.
-/

noncomputable section
namespace TriangleKeys.Appendix
open Finset Polynomial Shared

/-- A tensor with the variables `V` in each direction. -/
abbrev Tensor (V : Type) : Type := (Fin 3 → V) → Prop

namespace Tensor
variable {V : Type} (T : Tensor V)

/-- The `N`-th tensor power. -/
def pow (N : ℕ) : Tensor (Fin N → V) := fun v => ∀ t, T (v · t)

open Classical in
/-- The coefficient of a monomial. -/
def coefficient (v : Fin 3 → V) : ZMod 2 := if T v then 1 else 0

def rank [Finite V] : ℕ := tensorRank fun x y z => T.coefficient ![x, y, z]

/-- The border rank is at most `r`: modulo `X ^ (d + 1)`, the tensor `X ^ d T` is a sum of `r` products of three linear
forms whose coefficients are polynomials in `X`. -/
def HasBorderRank (r d : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (form : σ → Fin 3 → V → (ZMod 2)[X]), Fintype.card σ = r ∧
    ∀ v : Fin 3 → V, ∃ P : (ZMod 2)[X], ∑ s, ∏ j, form s j (v j) = X ^ d * P ∧ P.coeff 0 = T.coefficient v

variable {T} {r d : ℕ}

theorem HasBorderRank.pow (border : T.HasBorderRank r d) (N : ℕ) : (T.pow N).HasBorderRank (r ^ N) (d * N) := by
  obtain ⟨σ, _, form, rfl, identity⟩ := border
  refine ⟨Fin N → σ, inferInstance, fun s j v => ∏ t, form (s t) j (v t), by simp, fun v => ?_⟩
  choose P expansion constant using fun t => identity (v · t)
  refine ⟨∏ t, P t, ?_, ?_⟩
  · calc ∑ s : Fin N → σ, ∏ j, ∏ t, form (s t) j (v j t) = ∏ t, ∑ s, ∏ j, form s j (v j t) := by
          rw [Fintype.prod_sum]
          exact sum_congr rfl fun _ _ => prod_comm
      _ = X ^ (d * N) * ∏ t, P t := by simp [expansion, prod_mul_distrib, pow_mul]
  · simp only [coeff_zero_prod, constant, coefficient, Fintype.prod_boole]
    congr

/-- The coefficient of `X ^ d` in a product of three polynomials is a sum of at most `(d + 1) ^ 2` products of
coefficients. -/
theorem HasBorderRank.rank_le [Finite V] (border : T.HasBorderRank r d) : T.rank ≤ r * (d + 1) ^ 2 := by
  obtain ⟨σ, _, form, rfl, identity⟩ := border
  refine (tensorRank_le_card (σ := σ × Σ i : Fin (d + 1), Fin (i.val + 1)) (fun s x => (form s.1 0 x).coeff s.2.2.val)
    (fun s y => (form s.1 1 y).coeff (s.2.1.val - s.2.2.val)) (fun s z => (form s.1 2 z).coeff (d - s.2.1.val))
    fun x y z => ?_).trans ?_
  · obtain ⟨P, expansion, constant⟩ := identity ![x, y, z]
    rw [← constant, ← coeff_X_pow_mul P d, ← expansion, zero_add]
    simp [Fin.prod_univ_three, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, Fintype.sum_prod_type,
      Fintype.sum_sigma, sum_mul]
  · rw [Fintype.card_prod, Fintype.card_sigma]
    refine Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ (d + 1) fun i _ => ?_).trans_eq (by simp [sq]))
    rw [Fintype.card_fin]
    exact i.is_lt

end TriangleKeys.Appendix.Tensor
