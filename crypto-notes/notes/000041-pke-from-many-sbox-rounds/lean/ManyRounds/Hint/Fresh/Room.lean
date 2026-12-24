import ManyRounds.Hint.Slots

/-! # There is room in the target

All the stages up to j together use only a small part of the entries of an S-box. -/

noncomputable section
namespace ManyRounds.Freshness
open Pke Finset Function Classical

open Lists

variable {D u R : ℕ} {C : Design D u} {L : Lists C R}

/-- The entries of the target that are taken before stage j begins: position 0 of each line, and the entries of the
plaintexts of earlier stages. -/
def taken (P : ∀ j : Fin R, L.Placement j) (key : C.Key R) (pools : ∀ j : Fin R, L.Pools j) (j : Fin R)
    (τ : Test D (seedLength R D u)) : Finset (Word C.K) :=
  univ.filter fun w => w (τ.half + 1) = 0 ∨ ∃ i < j, ∃ σ, key.state (j + 1) ((P i).selected key (pools i) σ) τ.target = w

variable (large : Large R D u)
include large

theorem dimensions_le : R + 100 ≤ seedLength R D u ∧ 100 * D ^ 2 ≤ seedLength R D u := by
  have := large.gap_le
  have := large.wide
  have : R + 1 ≤ (R + 1) * D ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have : D ^ 2 ≤ (R + 1) * D ^ 2 := Nat.le_mul_of_pos_left _ R.succ_pos
  unfold gap at *
  omega

/-- Events of probability 2^-λ survive all our union bounds. -/
theorem union_le {k : ℕ} (h : k ≤ seedLength R D u ^ 4 * 4 ^ u) :
    (k : ℝ) / 2 ^ seedLength R D u ≤ 1 / seedLength R D u := by
  have pos := large.u_pos
  have long : 100 * u ≤ seedLength R D u :=
    (Nat.mul_le_mul_right u gap_ge).trans ((Nat.le_self_pow (by decide) _).trans large.logarithms)
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 (seedLength_pos R D u)), one_mul]
  generalize seedLength R D u = n at *
  have : n ≤ 2 ^ (n / 8 + 3) := by have := Nat.lt_two_pow_self (n := n / 8); rw [Nat.pow_add]; omega
  exact_mod_cast calc k * n ≤ n ^ 4 * 4 ^ u * n := Nat.mul_le_mul_right _ h
    _ = n ^ 5 * (2 ^ 2) ^ u := by rw [mul_right_comm]; rfl
    _ ≤ (2 ^ (n / 8 + 3)) ^ 5 * (2 ^ 2) ^ u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left this _)
    _ ≤ 2 ^ n := by rw [← pow_mul, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

theorem card_copy {j : ℕ} : 2 * Fintype.card (Copy R D u j) ≤ repeats R D u j ^ 4 := by
  have le := seedLength_le_repeats (R := R) (D := D) (u := u) j
  have six : 6 ≤ repeats R D u j := by have := dimensions_le large; omega
  calc _ = 6 * seedLength R D u ^ 2 * repeats R D u j := by simp only [Fintype.card_prod, Fintype.card_fin]; ring
    _ ≤ repeats R D u j * repeats R D u j ^ 2 * repeats R D u j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul six (Nat.pow_le_pow_left le _))
    _ = _ := by ring

/-- With the plaintexts of stage j itself, this is at most a fraction 1/t¹¹ of the table. -/
theorem card_taken (P : ∀ j : Fin R, L.Placement j) (key : C.Key R) (pools : ∀ j : Fin R, L.Pools j) (j : Fin R)
    (τ : Test D (seedLength R D u)) :
    (Fintype.card (L.Slot j) + #(taken P key pools j τ)) * repeats R D u j ^ 11 ≤ 4 ^ u := by
  have cover : taken P key pools j τ ⊆ univ.image (fun (v : C.K) s => if s = τ.half then v else 0) ∪
      (univ.filter (· < j)).biUnion fun i =>
        univ.image fun σ => key.state (j + 1) ((P i).selected key (pools i) σ) τ.target := fun w hw => by
    rcases (mem_filter.1 hw).2 with h | ⟨i, lt, σ, h⟩
    · exact mem_union_left _ (mem_image.2 ⟨w τ.half, mem_univ _,
        halves_ext τ.half (ite_eq_left rfl) ((ite_eq_right (other_half_ne _)).trans h.symm)⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, lt⟩, mem_image.2 ⟨σ, mem_univ _, h⟩⟩)
  have count : #(taken P key pools j τ) ≤ 2 ^ u + ∑ i ∈ univ.filter (· < j), Fintype.card (L.Slot i) :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans C.K.card.le)
      (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))))
  have earlier : (∑ i ∈ univ.filter (· < j), Fintype.card (L.Slot i)) * repeats R D u j ^ 12 ≤ R * 4 ^ u := by
    rw [sum_mul]
    refine (sum_le_card_nsmul _ _ (4 ^ u) fun i hi => ?_).trans
      (Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin R).le))
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (repeats_antitone (Nat.le_of_lt (mem_filter.1 hi).2)) _)).trans
      (L.card_slot large i.2)
  have axis : 2 ^ u * repeats R D u j ^ 12 ≤ 4 ^ u :=
    (Nat.mul_le_mul_left _ (repeats_pow_le j (by have := gap_ge (R := R) (D := D); omega))).trans (Nat.mul_pow 2 2 u).ge
  have own := L.card_slot large j.2
  have few : R + 2 ≤ repeats R D u j := le_trans (by have := dimensions_le large; omega) (seedLength_le_repeats j)
  refine Nat.le_of_mul_le_mul_right ?_ (repeats_pos R D u j)
  rw [mul_assoc, ← pow_succ, Nat.add_mul, mul_comm (4 ^ u)]
  have count := Nat.mul_le_mul_right (repeats R D u j ^ 12) count
  have few := Nat.mul_le_mul_right (4 ^ u) few
  rw [Nat.add_mul] at count few
  simp only [Nat.reduceAdd]
  omega

end ManyRounds.Freshness
