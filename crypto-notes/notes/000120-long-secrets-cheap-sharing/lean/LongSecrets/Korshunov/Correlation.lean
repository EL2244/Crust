import LongSecrets.Korshunov.Cube
/-!
# Many up-sets contain a given family

In a uniform up-set, the events that given sets are members are positively correlated. So if each set of some size is a member with
probability `p`, then asking for `M` more sets of that size keeps at least a fraction `p ^ M` of the up-sets.
-/
namespace LongSecrets
open Finset
variable {n : ℕ}

/-- The up-sets that contain all the sets in `𝒯`. -/
noncomputable def containing (𝒯 : Family n) : Finset (Family n) := {Γ ∈ upSets n | 𝒯 ⊆ Γ}

/-- The probability that a uniform up-set contains `A`. -/
noncomputable def chance (A : Finset (Fin n)) : ℝ := #(containing {A}) / #(upSets n)

/-- The sets of size more than `k`. -/
def larger (n k : ℕ) : Family n := univ.filter fun A : Finset (Fin n) => k < #A

@[simp] theorem mem_larger {k : ℕ} {A : Finset (Fin n)} : A ∈ larger n k ↔ k < #A := by simp [larger]

theorem chance_nonneg (A : Finset (Fin n)) : 0 ≤ chance A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Take all the sets of size more than `k`, and toss a coin for each set of size `k`. -/
theorem two_pow_le_card_containing (n k : ℕ) : 2 ^ n.choose k ≤ #(containing (larger n k)) := by
  rw [← card_level, ← card_powerset]
  refine card_le_card_of_surjOn (· ∩ level n k) fun S hS => ?_
  have hS : ∀ A ∈ S, #A = k := fun A hA => mem_level.1 (mem_powerset.1 hS hA)
  refine ⟨S ∪ larger n k, mem_filter.2 ⟨mem_upSets.2 fun A B hAB hA => ?_, subset_union_right⟩, ?_⟩
  · rcases hAB.eq_or_lt with rfl | h
    · exact hA
    have := card_lt_card h
    simp only [mem_coe, mem_union, mem_larger] at hA ⊢
    grind
  · ext A
    simp only [mem_inter, mem_union, mem_larger, mem_level]
    grind

/-- By symmetry, the chance depends only on the size of the set. -/
theorem chance_le_of_card_eq {A B : Finset (Fin n)} (h : #A = #B) : chance A ≤ chance B := by
  obtain ⟨π, rfl⟩ := Equiv.Perm.exists_map_finset_eq A B h
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  refine card_le_card_of_injOn (image (map π.toEmbedding)) (fun Γ hΓ => ?_) (image_injective (map_injective _)).injOn
  obtain ⟨up, hA⟩ := mem_filter.1 hΓ
  refine mem_filter.2 ⟨mem_upSets.2 fun C D hCD hC => ?_, by simpa using hA⟩
  obtain ⟨C, hCΓ, rfl⟩ := mem_image.1 hC
  refine mem_image.2 ⟨D.map π.symm.toEmbedding, mem_upSets.1 up (fun i hi => ?_) hCΓ, by ext; simp⟩
  simpa using hCD (mem_map_of_mem _ hi)

/-- Positive correlation. It follows from Daykin's inequality, as unions and intersections of up-sets are up-sets. -/
theorem chance_mul_le (A : Finset (Fin n)) (𝒯 : Family n) : chance A * #(containing 𝒯) ≤ #(containing (insert A 𝒯)) := by
  rw [chance, div_mul_eq_mul_div, div_le_iff₀' (Nat.cast_pos.2 card_upSets_pos)]
  norm_cast
  refine (le_card_infs_mul_card_sups _ _).trans (Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_)) <;>
    simp only [infs_subset_iff, sups_subset_iff, containing, mem_filter, mem_upSets]
  · exact fun Γ hΓ Δ hΔ => by simpa using hΓ.1.inter hΔ.1
  · exact fun Γ hΓ Δ hΔ => ⟨by simpa using hΓ.1.union hΔ.1, union_subset_union hΓ.2 hΔ.2⟩

/-- **The lower bound** on the number of up-sets that contain `𝒜` and all the sets of size more than `k`. -/
theorem le_card_containing (A : Finset (Fin n)) (k : ℕ) {𝒜 : Family n} (h : 𝒜 ⊆ level n #A) :
    chance A ^ #𝒜 * 2 ^ n.choose k ≤ #(containing (𝒜 ∪ larger n k)) := by
  induction 𝒜 using Finset.induction_on with
  | empty => rw [card_empty, pow_zero, one_mul, empty_union]; exact_mod_cast two_pow_le_card_containing n k
  | insert B 𝒜 hB ih =>
    rw [insert_subset_iff, mem_level] at h
    rw [card_insert_of_notMem hB, pow_succ', mul_assoc, insert_union]
    exact (mul_le_mul (chance_le_of_card_eq h.1.symm) (ih h.2) (mul_nonneg (pow_nonneg (chance_nonneg A) _) (by positivity))
      (chance_nonneg B)).trans (chance_mul_le B _)

end LongSecrets
