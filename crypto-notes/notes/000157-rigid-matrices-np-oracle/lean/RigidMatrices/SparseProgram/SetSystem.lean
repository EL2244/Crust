import Shared.Algebra.Codes.GilbertVarshamov

/-!
# Many sets, none nearly contained in another

Take a binary code on the Gilbert–Varshamov bound, and keep the words of the most frequent weight.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

/-- The entropy bound on the volume of a Hamming ball of relative radius `1 / 28`. -/
theorem ballVolume_le (u : ℕ) : Code.ballVolume 2 (112 * u) (4 * u) ≤ 2 ^ (25 * u) := by
  have bound := Code.ballVolume_mul_pow_le 2 (112 * u) (4 * u) (z := 1 / 32) (by norm_num) (by norm_num)
  have compare : (1 + (2 - 1 : ℕ) * (1 / 32) : ℝ) ^ (112 * u) ≤ 2 ^ (25 * u) * (1 / 32) ^ (4 * u) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) u
  exact_mod_cast le_of_mul_le_mul_right (bound.trans compare) (by positivity)

/-- There are nearly `2 ^ (87 u)` sets of places out of `112 u`, each with `2 u` places outside any other. -/
theorem exists_set_system (S : Type) [Fintype S] (u : ℕ) (few : (112 * u + 1) * Fintype.card S < 2 ^ (87 * u)) :
    ∃ I : S → Finset (Fin (112 * u)), ∀ a b, a ≠ b → 2 * u ≤ #(I a \ I b) := by
  classical
  obtain ⟨C, distance, large⟩ := Code.gilbert (Fin (112 * u)) Bool (4 * u)
  rw [Fintype.card_bool, Fintype.card_fin, Nat.card_eq_fintype_card] at large
  have many : 2 ^ (87 * u) ≤ Fintype.card C := Nat.le_of_mul_le_mul_right (by
    rw [← pow_add, ← add_mul]
    exact large.trans (Nat.mul_le_mul_left _ (ballVolume_le u))) (Nat.two_pow_pos (25 * u))
  let ones (x : C) : Finset (Fin (112 * u)) := {i | x.1 i}
  obtain ⟨w, -, popular⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := univ) (t := range (112 * u + 1))
    (f := fun x : C => #(ones x)) (n := Fintype.card S) (fun x _ => mem_range_succ_iff.2 (card_finset_fin_le _))
    nonempty_range_add_one (by rw [card_range]; exact few.le.trans many)
  obtain ⟨word⟩ := Function.Embedding.nonempty_of_card_le (popular.trans_eq (Fintype.card_subtype _).symm)
  refine ⟨fun a => ones (word a).1, fun a b ne => ?_⟩
  have symmetric := card_sdiff_comm ((word a).2.trans (word b).2.symm)
  have far : 4 * u + 1 ≤ hammingDist (word a).1.1 (word b).1.1 := by
    exact_mod_cast distance _ (word a).1.2 _ (word b).1.2 fun h => ne (word.injective (Subtype.ext (Subtype.ext h)))
  have split (x y : C) : hammingDist x.1 y.1 ≤ #(ones x \ ones y) + #(ones y \ ones x) := by
    refine le_trans (card_le_card fun i => ?_) (card_union_le ..)
    simp only [ones, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    cases x.1 i <;> simp
  have := split (word a).1 (word b).1
  dsimp only
  omega

end RigidMatrices.SparseProgram
