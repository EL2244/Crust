import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.Floor
import Standards.Sp80038eSecond

/-! # SP 800-38E, second text: lengths as numbers of bits -/
namespace Standards.Sp80038eSecond

/-- 3: the shapes of data units correspond to the lengths of 128 bits or more. -/
def Length.equiv : Length ≃ {bits : Nat // 128 ≤ bits} where
  toFun l := ⟨l.bits, by have := l.nonempty; unfold bits; omega⟩
  invFun n := ⟨n / 128, ⟨n % 128, by omega⟩, by omega⟩
  left_inv l := by cases l; simp [bits, Fin.ext_iff]; omega
  right_inv n := by simp [bits, Nat.div_add_mod]

theorem Length.blocks_eq (l : Length) : l.blocks = ceilDiv l.bits 128 := by
  have := l.rest.isLt
  simp only [blocks, bits, ceilDiv, Fin.ext_iff, Fin.val_zero]; split <;> omega

/-- 4: the length, measured in blocks, does not exceed `2^20`. -/
theorem Length.allowed_iff (l : Length) : l.Allowed ↔ (l.bits / 128 : ℚ) ≤ 2 ^ 20 := by
  rw [Allowed, blocks_eq, div_le_iff₀ (by norm_num), ceilDiv]; norm_cast; omega

/-- 5: either order of storage determines the parts, so an interface can give the order of the standard. -/
theorem Stealing.alternative_injective {k r : Nat} :
    Function.Injective (Stealing.alternative (k := k) (r := r)) := by
  rintro ⟨a, b, c, _⟩ ⟨a', b', c', _⟩ e
  obtain ⟨e, rfl⟩ := Vector.append_inj e
  obtain ⟨e, rfl⟩ := Vector.append_inj e
  congr; ext i hi j hj
  simpa [Vector.getElem_flatten, Nat.add_comm (i * 128), Nat.add_mul_div_right, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj] using congrArg (·[i * 128 + j]) e

end Standards.Sp80038eSecond
