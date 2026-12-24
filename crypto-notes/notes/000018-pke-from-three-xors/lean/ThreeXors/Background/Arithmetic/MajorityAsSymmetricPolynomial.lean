import Foundations.Circuit.Majority
import Foundations.Math.BinomialMod2
import Foundations.Extra

/-! # The majority as a symmetric polynomial

If J + 1 is a power of two, then the majority of 2J + 1 bits is their elementary symmetric polynomial of degree J + 1
over F₂ (`majority_eq_esymm`). This file serves other papers, and the main theorem does not need it. -/

open scoped Classical

noncomputable section

namespace Pke.Obf

open Finset

variable {J : ℕ}

/-- The elementary symmetric polynomial of degree `k` at a vector with `w` ones is `w` choose `k`, modulo 2. -/
theorem esymm_eq_choose {ι : Type} [Fintype ι] (k : ℕ) (x : ι → F2) :
    ∑ T ∈ univ.powersetCard k, ∏ i ∈ T, x i = (#{i | x i = 1}).choose k := by
  classical
  have one (T : Finset ι) : ∏ i ∈ T, x i = if T ⊆ ({i | x i = 1} : Finset ι) then 1 else 0 :=
    (F2.prod_eq_ite _ _ (by simp [subset_iff])).symm
  simp only [one, sum_boole, ← card_powersetCard]
  congr 2
  ext T
  simp [and_comm]

/-- For J + 1 a power of two and w ≤ 2J + 1, the binomial coefficient of w over J + 1 is odd exactly if w > J. So the
symmetric polynomial is the majority. -/
theorem majority_eq_esymm (hJ : ∃ α, J + 1 = 2 ^ α) (x : Fin (2 * J + 1) → F2) :
    majority x = ∑ T ∈ univ.powersetCard (J + 1), ∏ i ∈ T, x i := by
  obtain ⟨α, hα⟩ := hJ
  have le : #{i | x i = 1} ≤ 2 * J + 1 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [esymm_eq_choose, majority, Fintype.card_fin]
  split_ifs with h
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show J + 1 ≤ #{i | x i = 1} by omega)
    rw [ha, hα, choose_two_pow_add (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The majority of 2J + 1 copies of a bit corrects up to J errors. -/
theorem majority_add_of_few {e : Fin (2 * J + 1) → F2} (few : #{j | e j = 1} ≤ J) (μ : F2) :
    (majority fun j => μ + e j) = μ := by
  by_contra h
  have half := card_le_of_majority_ne h
  have total := card_filter_add_card_filter_not (s := univ) fun j => e j = 1
  simp only [add_eq_left, ← F2.ne_one_iff, ne_eq, not_not] at half
  rw [card_univ, Fintype.card_fin] at total
  omega

end Pke.Obf
