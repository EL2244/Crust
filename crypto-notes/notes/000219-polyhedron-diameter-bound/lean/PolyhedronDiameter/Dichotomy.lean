import PolyhedronDiameter.Containers
import PolyhedronDiameter.PartitionFunction.Correlation

/-!
# Two complexes either share many faces or split the elements (Lemma 7.3)

Disjoint dense sets for `R` serve as colors. If `L` is small inside their union, the elements split. If not, a dense set
for `L` overlaps one of the colors, and the two complexes share many faces on the overlap.
-/

namespace PolyhedronDiameter
open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {K L R : Family V} {D E : Finset V} {ρ h : ℝ}

local notation "n" => (Fintype.card V : ℝ)

/-- Alternative (i): `L` and `R` *share* many faces inside the large set `D`. -/
structure Share (ρ h : ℝ) (L R : Family V) (D : Finset V) : Prop where
  large : ρ ^ 2 * n / 4 ≤ #D
  many : lowerScale ρ h * #D / 2 ≤ Φ (L ∩ R) (weightOn D (lowerScale ρ h))

/-- Alternative (ii): `L` and `R` *split* `W` into a part where `L` is small and a part where `R` is small. -/
def Split (ρ h : ℝ) (L R : Family V) (W : Finset V) : Prop :=
  ∃ A ⊆ W, SmallInside ρ h L A ∧ SmallInside ρ h R (W \ A)

/-- **The colors.** After disjoint dense sets have been removed from `W`, the complex is small inside the remainder. -/
theorem IsComplex.exists_colors (hK : IsComplex K) (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h) (W : Finset V) :
    ∃ 𝒞 : Family V, (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧ (∀ E ∈ 𝒞, E ⊆ W ∧ IsDense ρ h K E) ∧
      SmallInside ρ h K (W \ 𝒞.biUnion id) := by
  classical
  obtain ⟨𝒞, colors, largest⟩ := exists_max_image
    {𝒞 : Family V | (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧ ∀ E ∈ 𝒞, E ⊆ W ∧ IsDense ρ h K E} card ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at colors largest
  refine ⟨𝒞, colors.1, colors.2, by_contra fun large => ?_⟩
  obtain ⟨E, sub, dense⟩ := hK.exists_dense pos le hh large
  obtain ⟨inside, disjoint⟩ := subset_sdiff.1 sub
  rw [disjoint_biUnion_right] at disjoint
  have new : E ∉ 𝒞 := fun old => by
    have large := dense.large
    rw [(disjoint_self_iff_empty E).1 (disjoint E old), card_empty, Nat.cast_zero] at large
    linarith [mul_nonneg pos.le (Nat.cast_nonneg (Fintype.card V))]
  refine (largest (insert E 𝒞) ⟨?_, (forall_mem_insert _ _ _).2 ⟨⟨inside, dense⟩, colors.2⟩⟩).not_gt
    (card_lt_card (ssubset_insert new))
  rw [coe_insert]
  exact colors.1.insert fun C hC _ => disjoint C hC

/-- A set covered by disjoint colors overlaps one of them at least as much as a random set would. -/
theorem exists_large_overlap {𝒞 : Family V} (disjoint : (𝒞 : Set (Finset V)).PairwiseDisjoint id)
    (cover : E ⊆ 𝒞.biUnion id) (ne : E.Nonempty) : ∃ C ∈ 𝒞, #E * #C ≤ #(E ∩ C) * Fintype.card V := by
  obtain ⟨C, hC, -⟩ := mem_biUnion.1 (cover ne.choose_spec)
  refine exists_le_of_sum_le ⟨C, hC⟩ ?_
  rw [← mul_sum, ← sum_mul]
  refine Nat.mul_le_mul ?_ ((card_biUnion disjoint).symm.trans_le (card_le_univ _))
  refine le_trans (card_le_card fun x hx => ?_) card_biUnion_le
  obtain ⟨C, hC, hxC⟩ := mem_biUnion.1 (cover hx)
  exact mem_biUnion.2 ⟨C, hC, mem_inter.2 ⟨hx, hxC⟩⟩

/-- On a fraction ρ/2 of a dense set, Φ still has three quarters of its largest possible value. -/
theorem IsDense.three_quarters (dense : IsDense ρ h K E) (hK : IsComplex K) (hb : 0 ≤ lowerScale ρ h) (sub : D ⊆ E)
    (large : ρ * #E / 2 ≤ #D) : 3 / 4 * (lowerScale ρ h * #D) ≤ Φ K (weightOn D (lowerScale ρ h)) := by
  have split := hK.Φ_le_add (sdiff_union_of_subset sub).ge hb
  have rest := hK.Φ_le_card (E \ D) hb
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)] at rest
  linarith [dense.full, mul_le_mul_of_nonneg_left large hb]

/-- Two complexes share many faces on the overlap of two dense sets. -/
theorem IsDense.share [Nonempty V] {C : Finset V} (hE : IsDense ρ h L E) (hC : IsDense ρ h R C) (hL : IsComplex L)
    (hR : IsComplex R) (pos : 0 < ρ) (hb : 0 ≤ lowerScale ρ h) (overlap : (#E * #C : ℝ) ≤ #(E ∩ C) * n) :
    Share ρ h L R (E ∩ C) := by
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have ofE : ρ * #E / 2 ≤ #(E ∩ C) := le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left hC.large.le (Nat.cast_nonneg #E)]) hn
  have ofC : ρ * #C / 2 ≤ #(E ∩ C) := le_of_mul_le_mul_right
    (by linarith [mul_le_mul_of_nonneg_left hE.large.le (Nat.cast_nonneg #C)]) hn
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hE.large.le pos.le], ?_⟩
  have correlation := le_Φ_inter hL hR (weightOn_nonneg (E ∩ C) hb)
  rw [sum_weightOn] at correlation
  linarith [hE.three_quarters hL hb inter_subset_left ofE, hC.three_quarters hR hb inter_subset_right ofC]

/-- **Lemma 7.3, the dichotomy.** -/
theorem share_or_split [Nonempty V] (hL : IsComplex L) (hR : IsComplex R) (pos : 0 < ρ) (le : ρ ≤ 1) (hh : 0 < h)
    (W : Finset V) : (∃ D ⊆ W, Share ρ h L R D) ∨ Split ρ h L R W := by
  obtain ⟨𝒞, disjoint, colors, remainder⟩ := hR.exists_colors pos le hh W
  by_cases small : SmallInside ρ h L (𝒞.biUnion id)
  · exact .inr ⟨_, biUnion_subset.2 fun C hC => (colors C hC).1, small, remainder⟩
  obtain ⟨E, cover, dense⟩ := hL.exists_dense pos le hh small
  have ne : E.Nonempty := card_pos.1 <| Nat.cast_pos.1 <|
    (div_nonneg (mul_nonneg pos.le (Nat.cast_nonneg _)) zero_le_two).trans_lt dense.large
  obtain ⟨C, hC, overlap⟩ := exists_large_overlap disjoint cover ne
  exact .inl ⟨E ∩ C, inter_subset_right.trans (colors C hC).1,
    dense.share (colors C hC).2 hL hR pos (lowerScale_pos pos le hh).le (by exact_mod_cast overlap)⟩

end PolyhedronDiameter
