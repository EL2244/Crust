import MerkleOptimal.Oracles.OnePermutation

/-!
# The weight of entries that may collide

For one permutation of `N` points, a set of entries with `d` different values and `ι` collisions has the weight
`p^ι / (N)_d`. This is the factor that the key contributes to `Λ` in the proof of Lemma 12.1.
-/

noncomputable section
namespace MerkleOptimal
open Finset
open scoped Classical

variable {B : Type} [Fintype B] {p : ℝ} {P F G : Finset (B × B)}

/-- `p^ι / (N)_d`. -/
def permWeight (p : ℝ) (F : Finset (B × B)) : ℝ :=
  p ^ (#F - #(F.image Prod.snd)) / (Fintype.card B).descFactorial #(F.image Prod.snd)

theorem permWeight_nonneg (nonneg : 0 ≤ p) (F : Finset (B × B)) : 0 ≤ permWeight p F :=
  div_nonneg (pow_nonneg nonneg _) (Nat.cast_nonneg _)

theorem permWeight_eq_prPerm (h : PartialInjection F) : permWeight p F = prPerm F := by
  rw [permWeight, card_image_of_injOn h.injOn_snd, Nat.sub_self, pow_zero, prPerm_eq h]

theorem permWeight_eq_mul {f g : B × B} (hf : f ∈ F) (hg : g ∈ F) (ne : f ≠ g) (collide : f.2 = g.2) :
    permWeight p F = p * permWeight p (F.erase g) := by
  have values : F.image Prod.snd = (F.erase g).image Prod.snd := by
    conv_lhs => rw [← insert_erase hg, image_insert, ← collide]
    exact insert_eq_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨ne, hf⟩))
  rw [permWeight, permWeight, values, ← card_erase_add_one hg, Nat.sub_add_comm card_image_le, pow_succ', mul_div_assoc]

/-- Draw the entries `G` independently of `F`, knowing only `P`. A new value is then no likelier than it really is, and
a colliding value has probability at most `p`. -/
theorem le_permWeight (nonneg : 0 ≤ p) (sub : P ⊆ F) (new : Disjoint F G)
    (room : G.Nonempty → 1 ≤ p * (Fintype.card B - #P - #G : ℝ)) :
    prPerm F * prPermGiven P G ≤ permWeight p (F ∪ G) := by
  obtain impossible | hF := em' (PartialInjection F)
  · simpa [prPerm_eq_zero impossible] using permWeight_nonneg nonneg (F ∪ G)
  obtain impossible | hG := em' (PartialInjection (P ∪ G))
  · simpa [prPermGiven_eq_zero impossible] using permWeight_nonneg nonneg (F ∪ G)
  -- The entries `G` have `k` new values and `ι` collisions, and with `P` they leave `n` entries of the table free.
  obtain ⟨k, values⟩ := Nat.exists_eq_add_of_le
    ((card_image_of_injOn hF.injOn_snd).ge.trans (card_le_card (image_subset_image (subset_union_left (s₂ := G)))))
  obtain ⟨ι, size⟩ : ∃ ι, #G = k + ι := Nat.exists_eq_add_of_le <|
    Nat.le_of_add_le_add_left (values.ge.trans (card_image_le.trans (card_union_le F G)))
  obtain ⟨n, total⟩ := Nat.exists_eq_add_of_le ((card_union_of_disjoint (new.mono_left sub)).ge.trans hG.card_le)
  have fits : #F + k ≤ Fintype.card B := values ▸ card_le_univ _
  have given : prPermGiven P G = 1 / ((n + ι + k).descFactorial k * (n + ι).descFactorial ι) := by
    rw [prPermGiven_eq hG, sdiff_eq_self_of_disjoint (new.mono_left sub).symm, size,
      show Fintype.card B - #P = n + ι + k by omega, descFactorial_add, Nat.add_sub_cancel, Nat.cast_mul]
  have weight : permWeight p (F ∪ G) = p ^ ι / (Fintype.card B).descFactorial (#F + k) := by
    rw [permWeight, values, card_union_of_disjoint new, show #F + #G - (#F + k) = ι by omega]
  have collisions : 1 ≤ p ^ ι * (n + ι).descFactorial ι := by
    obtain rfl | pos := ι.eq_zero_or_pos
    · simp
    have room : 1 ≤ p * n := (room (card_pos.1 (by omega))).trans_eq (by rw [total]; push_cast; ring)
    refine ((one_le_pow₀ room).trans_eq (mul_pow p n ι)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg nonneg _))
    exact_mod_cast (Nat.pow_le_pow_left (by omega) ι).trans (Nat.pow_sub_le_descFactorial (n + ι) ι)
  have fresh : ((Fintype.card B).descFactorial (#F + k) : ℝ) ≤
      (Fintype.card B).descFactorial #F * (n + ι + k).descFactorial k := by
    have := card_le_card sub
    exact_mod_cast (descFactorial_add _ _ _).trans_le (Nat.mul_le_mul_left _ (Nat.descFactorial_le k (by omega)))
  rw [prPerm_eq hF, given, weight, one_div_mul_one_div, div_le_div_iff₀ ?_ (cast_descFactorial_pos fits)]
  · exact (mul_le_mul collisions fresh (Nat.cast_nonneg _) (zero_le_one.trans collisions)).trans_eq (by ring)
  · refine mul_pos ?_ (mul_pos ?_ ?_) <;> exact cast_descFactorial_pos (by omega)

end MerkleOptimal
