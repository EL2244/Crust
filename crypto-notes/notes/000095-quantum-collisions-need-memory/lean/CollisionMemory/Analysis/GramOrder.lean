import CollisionMemory.Analysis.Gram

/-! # Comparing Gram kernels, and their logarithms -/

noncomputable section
namespace CollisionMemory
open Finset Filter ComplexConjugate
variable {α β κ : Type} {K K' K'' H H' : α → α → ℂ}

theorem isGram_one : IsGram fun _ _ : α => 1 := (IsGram.rankOne fun _ => 1).congr fun _ _ => by simp

/-- A combination of exponentials of a Gram kernel is a Gram kernel, if its power series has no negative coefficient. -/
theorem IsGram.exp_combination [Fintype κ] (h : IsGram K) (w r : κ → ℝ) (nonneg : ∀ n : ℕ, 0 ≤ ∑ i, w i * r i ^ n) :
    IsGram fun p q => ∑ i, (w i : ℂ) * Complex.exp (r i * K p q) := by
  refine IsGram.of_tendsto
    (K := fun n p q => ∑ i, (w i : ℂ) * ∑ m ∈ range n, (r i * K p q) ^ m / m.factorial) (fun n => ?_)
    fun p q => tendsto_finsetSum _ fun i _ => (tendsto_exp_series _).const_mul _
  refine (IsGram.sum (range n) fun m _ =>
    (h.pow m).smul (div_nonneg (nonneg m) (Nat.cast_nonneg m.factorial))).congr fun p q => ?_
  push_cast
  simp only [mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring

/-- Every combination of vectors is at most as long for the inner products `K` as for `K'`. -/
def GramLE (K K' : α → α → ℂ) : Prop := IsGram fun p q => K' p q - K p q

@[inherit_doc] scoped infix:50 " ≼ " => GramLE

/-- The exponent of the inner products of the multiples `exp(c p) e(b p)` of exponential vectors. -/
def IsLogGram (K : α → α → ℂ) : Prop := ∃ c : α → ℂ, IsGram fun p q => K p q - conj (c p) - c q

namespace IsLogGram

theorem comp (h : IsLogGram K) (φ : β → α) : IsLogGram fun p q => K (φ p) (φ q) :=
  let ⟨c, h⟩ := h
  ⟨fun p => c (φ p), h.comp φ⟩

theorem sum [Fintype κ] {K : κ → α → α → ℂ} (h : ∀ y, IsLogGram (K y)) {ν : κ → ℝ} (nonneg : ∀ y, 0 ≤ ν y) :
    IsLogGram fun p q => ∑ y, (ν y : ℂ) * K y p q := by
  choose c h using h
  refine ⟨fun p => ∑ y, (ν y : ℂ) * c y p, (IsGram.sum univ fun y _ => (h y).smul (nonneg y)).congr fun p q => ?_⟩
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_sub, sum_sub_distrib]

theorem exp (h : IsLogGram K) : IsGram fun p q => Complex.exp (K p q) := by
  obtain ⟨c, h⟩ := h
  refine ((IsGram.rankOne fun p => Complex.exp (c p)).mul h.exp).congr fun p q => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- An inequality between exponents, up to a constant, gives one between the kernels. -/
theorem exp_le (h : IsLogGram K) (b : ℝ) (le : IsGram fun p q => K' p q + b - K p q) :
    (fun p q => Complex.exp (K p q)) ≼ fun p q => Real.exp b * Complex.exp (K' p q) := by
  have excess := le.exp_combination ![1, -1] ![1, 0] fun n => by cases n <;> simp [Fin.sum_univ_two]
  refine (h.exp.mul excess).congr fun p q => ?_
  have := Complex.exp_ne_zero (K p q)
  simp [Fin.sum_univ_two, Complex.exp_sub, Complex.exp_add]
  field_simp
  ring

end IsLogGram
end CollisionMemory
