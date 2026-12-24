import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Standards.Modes.Lemmas
import Standards.Sp80038e

/-! What SP 800-38E states of lengths and orderings. -/
namespace Standards.Sp80038e
variable {m u : ℕ}

theorem PossibleLength_iff (len : ℕ) : PossibleLength len ↔ ∃ m u, 1 ≤ m ∧ u < 128 ∧ len = m * 128 + u :=
  ⟨fun h => ⟨len / 128, len % 128, by unfold PossibleLength at h; omega⟩, by unfold PossibleLength; omega⟩

theorem PermittedLength_iff (len : ℕ) : PermittedLength len ↔ (len / 128 : ℚ) ≤ 2 ^ 20 := by
  rw [PermittedLength, div_le_iff₀ (by norm_num)]; norm_cast

theorem KeySize_iff (len : ℕ) : KeySize len ↔ len ∈ variants.map (·.2) := by simp [KeySize, variants]

/-- The mechanism for swapping: where the alternative ordering stores each bit of the data unit. -/
theorem getElem_alternative (C : Sp80038a.Blocks 128 (m + 1) u) (h) (k : ℕ) (hk : k < m * 128 + u) : C.toBits[k] =
    (alternative C h)[if k < (m - 1) * 128 then k else if k < m * 128 then k + u else k - 128]'(by
      split_ifs <;> omega) := by
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [Sp80038a.Blocks.toBits, alternative, Vector.getElem_cast, Vector.getElem_append, Vector.getElem_flatten,
    getElem_first, Vector.getElem_toList, Nat.add_sub_cancel]
  split_ifs <;> try omega
  · rfl
  · exact getElem_congr (getElem_congr rfl (by omega) _) (by omega) _
  · exact getElem_congr rfl (by omega) _

theorem retrieve_alternative (C : Sp80038a.Blocks 128 (m + 1) u) (h) :
    retrieve m u (alternative C h) ⟨h.1, C.sizes.2.1, h.2⟩ = C.toBits := by
  ext k hk
  rw [getElem_alternative C h k hk]
  simp only [retrieve, Vector.getElem_cast, Vector.getElem_append, getElem_MSB, getElem_LSB, Vector.getElem_toList,
    Vector.length_toList]
  split_ifs <;> first | omega | exact getElem_congr rfl (by omega) _

end Standards.Sp80038e
