import FeistelBeyondBirthday.Degree.Polynomials
import FeistelBeyondBirthday.Degree.Bias

/-! # From small biases to exact independence (Lemma 8.3)

To make a cipher exactly `D`-wise independent, subtract from its density the part that polynomials of degree `D` can see. That part
is small on average. For two ciphers in a row it is small at every permutation, so a small constant repairs the sign. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {μ μ' : Law (Perm V)} {S : ℝ} {L : Perm V → ℝ}

/-- To polynomials of degree `D`, the cipher `μ` looks as if it had the density `1 + L`. -/
def LooksLike (D : ℕ) (μ : Law (Perm V)) (L : Perm V → ℝ) : Prop :=
  ∀ P ∈ polynomials V D, μ.ex P - (unif (Perm V)).ex P = (unif (Perm V)).ex fun π => P π * L π

theorem LooksLike.ex_eq_zero (h : LooksLike D μ L) : (unif (Perm V)).ex L = 0 := by
  simpa using (h _ (const_mem_polynomials 1)).symm

/-- The part of the density of degree 1 to `D` is small on average. -/
theorem Fools.exists_looksLike (h : Fools μ D S) :
    ∃ L ∈ polynomials V D, LooksLike D μ L ∧ ((unif (Perm V)).ex fun π => L π ^ 2) ≤ S := by
  obtain ⟨L, hL, perp⟩ := exists_sub_mem_perp (fun π => Fintype.card (Perm V) * μ.mass π - 1) D
  have looks : LooksLike D μ L := fun P hP => by
    have same := Submodule.mem_perp.1 perp P hP
    rw [dotProduct_sub, sub_eq_zero] at same
    rw [ex_unif, ex_unif, ← dotProduct, ← same, μ.ex_eq_sum_mass, dotProduct, sum_div, sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun π _ => by field_simp
  refine ⟨L, hL, looks, le_of_not_gt fun large => ?_⟩
  have := h L hL
  simp only [looks L hL, ← sq] at this
  nlinarith [h.nonneg]

theorem LooksLike.andThen (h : LooksLike D μ' L) (μ : Law (Perm V)) :
    LooksLike D (andThen μ μ') fun τ => μ.ex fun π => L (τ * π⁻¹) := fun P hP => by
  simp only [← μ.ex_const_mul]
  rw [Law.ex_comm, ← μ.ex_const ((unif (Perm V)).ex P), FeistelBeyondBirthday.andThen, Law.ex_bind, ← μ.ex_sub]
  refine μ.ex_congr fun π => ?_
  rw [← ex_unif_equiv (Equiv.mulRight π) P, ← ex_unif_equiv (Equiv.mulRight π) fun τ => P τ * L (τ * π⁻¹)]
  simpa using h _ (mul_right_mem_polynomials hP π)

/-- For two ciphers in a row, it is small at every permutation. -/
theorem Fools.exists_looksLike_andThen (h : Fools μ D S) (h' : Fools μ' D S) :
    ∃ L, LooksLike D (andThen μ μ') L ∧ ∀ τ, L τ ≤ S := by
  obtain ⟨L, hL, looks, small⟩ := h'.exists_looksLike
  refine ⟨_, looks.andThen μ, fun τ => (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h.nonneg)⟩
  have uniform (f : Perm V → ℝ) : ((unif (Perm V)).ex fun π => f (τ * π⁻¹)) = (unif (Perm V)).ex f :=
    ex_unif_equiv ((Equiv.inv _).trans (Equiv.mulLeft τ)) f
  have := h _ (inv_mem_polynomials (mul_left_mem_polynomials hL τ))
  rw [uniform L, uniform fun π => L π ^ 2, looks.ex_eq_zero, sub_zero] at this
  exact this.trans (sq S ▸ mul_le_mul_of_nonneg_left small h.nonneg)

/-- Subtract `L` from the density, add the constant `S`, and normalize. -/
theorem LooksLike.exists_wiseIndependent (h : LooksLike D μ L) (small : ∀ π, L π ≤ S) :
    ∃ ν, WiseIndependent D ν ∧ ∀ π, μ.mass π ≤ (1 + S) * ν.mass π := by
  have hS : 0 < 1 + S := by linarith [h.ex_eq_zero, (unif (Perm V)).ex_le_const small]
  let p (π : Perm V) : ℝ := (μ.mass π + (unif (Perm V)).mass π * (S - L π)) / (1 + S)
  have dominates (π : Perm V) : μ.mass π ≤ (1 + S) * p π := by
    rw [mul_div_cancel₀ _ hS.ne']
    exact le_add_of_nonneg_right (mul_nonneg (Law.mass_nonneg _ _) (sub_nonneg.2 (small π)))
  have unbiased (P) (hP : P ∈ polynomials V D) : ∑ π, p π * P π = (unif (Perm V)).ex P :=
    calc ∑ π, p π * P π = (μ.ex P + S * (unif (Perm V)).ex P - (unif (Perm V)).ex fun π => P π * L π) / (1 + S) := by
          simp only [Law.ex_eq_sum_mass, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
          exact sum_congr rfl fun π _ => by simp only [p]; ring
      _ = _ := by rw [← h P hP, div_eq_iff hS.ne']; ring
  refine ⟨.ofMass p (fun π => (mul_nonneg_iff_of_pos_left hS).1 ((μ.mass_nonneg π).trans (dominates π)))
    (by simpa using unbiased _ (const_mem_polynomials 1)), wiseIndependent_iff.2 unbiased, fun π => ?_⟩
  rw [Law.mass_ofMass]
  exact dominates π

end FeistelBeyondBirthday
