import Mathlib
/-! Bidegrees of bivariate polynomials R[W][U]; nonzero solutions of underdetermined systems. -/
open Polynomial Finset
namespace CorrAgreeCount
variable {R : Type} [CommRing R]

/-- degree in the inner variable -/
noncomputable def dW (G : R[X][X]) : ℕ := (Bivariate.swap G).natDegree

theorem coeff_swap (G : R[X][X]) (i j : ℕ) : ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial k c =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

theorem dW_le_iff {G : R[X][X]} {h : ℕ} : dW G ≤ h ↔ ∀ k, (G.coeff k).natDegree ≤ h := by
  unfold dW
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro H k N hN; rw [← coeff_swap, H N hN, coeff_zero]
  · intro H N hN; ext k; rw [coeff_swap, H k N hN, coeff_zero]

theorem dW_add_le {A B : R[X][X]} {h : ℕ} (a : dW A ≤ h) (b : dW B ≤ h) : dW (A + B) ≤ h := by
  unfold dW at *; rw [map_add]; exact (natDegree_add_le _ _).trans (max_le a b)
theorem dW_mul_le (A B : R[X][X]) : dW (A * B) ≤ dW A + dW B := by
  unfold dW; rw [map_mul]; exact natDegree_mul_le
theorem dW_mul [IsDomain R] {A B : R[X][X]} (a : A ≠ 0) (b : B ≠ 0) : dW (A * B) = dW A + dW B := by
  unfold dW; rw [map_mul]; exact natDegree_mul (by simpa using a) (by simpa using b)
theorem dW_C (p : R[X]) : dW (C p) ≤ p.natDegree :=
  dW_le_iff.2 fun k => by rw [coeff_C]; split_ifs <;> simp
theorem dW_X : dW (X : R[X][X]) ≤ 0 :=
  dW_le_iff.2 fun k => by rw [coeff_X]; split_ifs <;> simp

theorem exists_sol [Nontrivial R] {ι κ : Type} [Fintype ι] [Fintype κ] (h : Fintype.card κ < Fintype.card ι)
    (M : κ → ι → R) : ∃ c : ι → R, c ≠ 0 ∧ ∀ k, ∑ i, c i * M k i = 0 := by
  classical
  by_contra hh
  push Not at hh
  have inj : Function.Injective (Matrix.mulVecLin (Matrix.of M)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra h0
    obtain ⟨k, hk⟩ := hh c h0
    apply hk
    have := congrFun hc k
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  exact absurd (card_le_of_injective R _ inj) (by omega)
end CorrAgreeCount
