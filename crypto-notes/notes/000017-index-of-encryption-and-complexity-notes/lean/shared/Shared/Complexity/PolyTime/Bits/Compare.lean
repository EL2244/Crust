import Shared.Complexity.PolyTime.Bits.Positions

/-! Digitwise comparison of binary numbers, with no requirement that their values be small. -/

noncomputable section

namespace Complexity

universe u

/-- The order of two numbers is determined by the most significant digit in which they differ. -/
private theorem lt_iff_testBit {m n l : ℕ} (hm : m < 2 ^ l) (hn : n < 2 ^ l) : m < n ↔
    ∃ i < l, m.testBit i = false ∧ n.testBit i = true ∧ ∀ j < l, i < j → m.testBit j = n.testBit j := by
  have high {k j : ℕ} (hk : k < 2 ^ l) (hj : l ≤ j) : k.testBit j = false :=
    Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right two_pos hj))
  refine ⟨fun lt => ?_, fun ⟨i, _, zero, one, same⟩ => Nat.lt_of_testBit i zero one fun j hj => ?_⟩
  · obtain ⟨i, differ, above⟩ := Nat.exists_most_significant_bit (Nat.xor_ne_zero_iff.2 lt.ne)
    have same (j) (hj : i < j) : m.testBit j = n.testBit j := by simpa using above j hj
    have digits : m.testBit i = false ∧ n.testBit i = true := by
      cases hi : m.testBit i
      · simpa [hi] using differ
      · exact absurd (Nat.lt_of_testBit i (by simpa [hi] using differ) hi fun j hj => (same j hj).symm) lt.asymm
    exact ⟨i, lt_of_not_ge fun hi => by simp [high hn hi] at digits, digits.1, digits.2, fun j _ => same j⟩
  · rcases lt_or_ge j l with h | h
    exacts [same j h hj, (high hm h).trans (high hn h).symm]

variable {α : Type u} {e : α → Tree} {b c : α → ℕ} {x : ∀ a, Fin (b a) → F2} {y : ∀ a, Fin (c a) → F2}

theorem PTime.testBit_num {i : α → ℕ} (hx : PTime e x) (hi : PTime e i) :
    PTime e fun a => (Complexity.num (x a)).testBit (i a) := by
  have := of_listed_fin hx.listed
  have digit : PTime e fun a => if h : i a < b a then Decidable.decide (x a ⟨i a, h⟩ = 1) else false := by ptime
  refine digit.congr fun a => ?_
  split_ifs with h
  · rw [← congrFun (bin_num (x a)) ⟨i a, h⟩, Complexity.bin, binDigit]
    cases (Complexity.num (x a)).testBit (i a) <;> rfl
  · exact Nat.testBit_lt_two_pow ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))

theorem PDec.num_lt_num (hx : PTime e x) (hy : PTime e y) : PDec e fun a => num (x a) < num (y a) := by
  have := PTime.of_listed_fin hx.listed
  have := PTime.of_listed_fin hy.listed
  refine PDec.congr ?_ fun a => lt_iff_testBit (l := b a + c a)
    ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)))
    ((num_lt _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)))
  ptime [PTime.testBit_num, PDec.ballLT]

end Complexity
