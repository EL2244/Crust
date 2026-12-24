import ShannonKEM.Definitions.Decoder
/-!
# The decoder finds a polynomial that wins

A winning polynomial is covered by a pattern that is allowed however the blocks of equal reliability
are ordered. So the decoder interpolates it, and no other polynomial is as near.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Finset ReedSolomon
variable {n : ℕ} {L : Level}

/-- A block that comes after the first or the second altered block is at most as reliable. -/
theorem first_two_altered (place : Fin n ↪ ℕ) (S : Fin n → ℕ) (sorted : ∀ i j,
    place i < place j → S j ≤ S i) (altered : Finset (Fin n)) (two : 2 ≤ altered.card) :
    ∃ a ∈ altered, ∃ b ∈ altered, a ≠ b ∧ ∀ i, min 2 (altered.filter (place · < place i)).card ≤
    (if S i ≤ S a then 1 else 0) + if S i ≤ S b then 1 else 0 := by
  obtain ⟨a, ha, first⟩ := exists_min_image altered place (card_pos.1 (by omega))
  obtain ⟨b, hb, second⟩ := exists_min_image (altered.erase a) place
    (card_pos.1 (by rw [card_erase_of_mem ha]; omega))
  refine ⟨a, ha, b, mem_of_mem_erase hb, (ne_of_mem_erase hb).symm, fun i => ?_⟩
  have ab := first b (mem_of_mem_erase hb)
  by_cases afterSecond : place b < place i
  · rw [ite_eq_left (sorted a i (by omega)), ite_eq_left (sorted b i afterSecond)]
    exact min_le_left _ _
  by_cases afterFirst : place a < place i
  · have : altered.filter (place · < place i) ⊆ {a} := fun c hc => mem_singleton.2 <| by
      by_contra other
      have := second c (mem_erase.2 ⟨other, (mem_filter.1 hc).1⟩)
      have := (mem_filter.1 hc).2
      omega
    have := card_le_card this
    rw [card_singleton] at this
    rw [ite_eq_left (sorted a i afterFirst)]
    omega
  · rw [filter_false_of_mem fun c hc => by have := first c hc; omega]
    exact Nat.zero_le _

/-- The pattern that covers a polynomial is allowed, in every order by reliability. -/
theorem allowed_of_covered (room : L.k + 2 ≤ n) {rank S : Fin n → ℕ} (covered : L.Covered rank S)
    (place : Fin n ↪ ℕ) (sorted : ∀ i j, place i < place j → S j ≤ S i) :
    ∃ I, L.Allows place I ∧ ∀ i r, I i = some r → rank i = r := by
  obtain ⟨kept, count, cheap⟩ := covered
  obtain ⟨I, hI⟩ : ∃ I : TestPattern n, ∀ i, I i = if i ∈ kept then some (rank i) else none :=
    ⟨_, fun _ => rfl⟩
  have notErased : univ.filter (I · ≠ none) = kept := by ext; simp [hI]
  have unaltered : univ.filter (I · = some 0) = {i ∈ kept | rank i = 0} := by ext; simp [hI]
  have changed : univ.filter (fun i => (I i).getD 0 ≠ 0) = {i ∈ kept | rank i ≠ 0} := by
    ext i
    by_cases h : i ∈ kept <;> simp [hI, h]
  have length (i) : ((I i).getD 0).size = if i ∈ kept then (rank i).size else 0 := by
    by_cases h : i ∈ kept <;> simp [hI, h]
  refine ⟨I, ⟨by rw [notErased, count], ?_⟩, fun i r => by simp [hI]⟩
  rw [changed, unaltered]
  rcases cheap with best | ⟨l, most, short, budget⟩
  · exact .inl (card_eq_zero.2 (filter_false_of_mem fun i hi h => h (filter_eq_self.1 best i hi)))
  have longest : (univ.sup fun i => ((I i).getD 0).size) ≤ l := Finset.sup_le fun i _ => by
    rw [length]
    split
    · exact short i ‹_›
    · exact Nat.zero_le _
  have two : 2 ≤ #(univ.filter (I · ≠ some 0)) := by
    have := card_le_card (show keptᶜ ⊆ univ.filter (I · ≠ some 0) from fun i h => by
      simp [hI, mem_compl.1 h])
    rw [card_compl, Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, b, hb, different, before⟩ := first_two_altered place S sorted _ two
  have isAltered {a} (h : a ∈ univ.filter (I · ≠ some 0)) : a ∉ {i ∈ kept | rank i = 0} := by
    rw [← unaltered]
    simpa using h
  refine .inr ⟨longest.trans most,
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ longest) _) ?_⟩
  simp only [length, Finset.sum_ite_mem, univ_inter]
  refine budget a b _ different (isAltered ha) (isAltered hb) ?_
  simp only [filter_filter] at before
  refine (sum_le_sum fun i _ => before i).trans_eq ?_
  rw [sum_add_distrib, ← card_filter, ← card_filter]

theorem eq_of_wins (room : L.k + 2 ≤ n) {s : Fin n → Symbol L.h → ℕ} {pad c c'}
    (wins : L.Wins s pad c) (chosen : L.Chooses s pad c') : c' = c := by
  obtain ⟨place, sorted, -, nearest⟩ := chosen
  by_contra other
  exact (wins.2 c' other).not_ge (nearest c (allowed_of_covered room wins.1 place sorted))

end ShannonKEM.KEM.Correctness
