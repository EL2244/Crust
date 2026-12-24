import Validator.ValidatorProofs.Base
import Validator.ValidatorParts.Sig
set_option linter.unusedSimpArgs false
namespace ByteValidator
theorem apart : Apart := by
  have k : ∀ (o w : ℕ) (p : Pt) j, p.length = 128 → o + w = 8 → let q := p.take o ++ le w j ++ p.drop 8
      q.take o = p.take o ∧ (q.drop o).take w = le w j ∧ q.drop 8 = p.drop 8 := fun o w p j l e => by
    have : (p.take o).length = o := List.length_take_of_le (by omega)
    refine ⟨by rw [List.append_assoc, List.take_left' this], by rw [List.append_assoc, List.drop_left' this, List.take_left' (le_len _ _)],
      List.drop_left' (by simp; omega)⟩
  let o : Pt → ℕ := fun q => if q[0]! < 32 then if q[1]! < 2 then 8 else 4 else if q[5]! ≠ 2 then 8 else 7
  have g : ∀ p j, j < blocks p → (let q := call p j; (q.take (o q) ++ zero (8 - o q) ++ q.drop 8, val ((q.drop (o q)).take (8 - o q)))) = (p, j) := by
    intro p j h
    unfold blocks at h
    split at h; · omega
    obtain ⟨a, b, c, d, e, f, g, i, r, rfl⟩ : ∃ a b c d e f g i r, p = a :: b :: c :: d :: e :: f :: g :: i :: r := by
      rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨i, r⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all
    by_cases x : a < 32
    · by_cases y : b < 2
      · obtain rfl : j = 0 := by simpa [x, y] using h
        simp [call, o, x, y, zero, val]
      · have : j < 512 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ i = 0 := by
          simp [x, y, val] at h; split at h <;> simp_all
        obtain ⟨l, rfl, rfl, rfl, rfl⟩ := this
        by_cases z : j = 0 <;> simp [call, o, x, y, z, zero, val, le]; omega
    · by_cases y : f = 2
      · have : j < 256 ∧ i = 0 := by simp [x, y] at h; split at h <;> simp_all
        obtain ⟨l, rfl⟩ := this
        by_cases z : j = 0 <;> simp [call, o, x, y, z, zero, val, le]; omega
      · obtain rfl : j = 0 := by simpa [x, y] using h
        simp [call, o, x, y, zero, val]
  intro p p' j j' h h' e
  have := g p j h
  rw [e] at this
  exact Prod.mk.inj (this.symm.trans (g p' j' h'))
end ByteValidator
