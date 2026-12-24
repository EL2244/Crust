import VrfRefine.Vole.Words
/-! # Lists read by places, and numbers from bits -/
namespace VrfRefine.Vole
open Vrf.Math (bit)
variable {α β γ : Type} [Inhabited α] [Inhabited β] {f : α → γ} {g : β → γ} {t : List α} {s : List β}
theorem map_eq_map : t.map f = s.map g ↔ t.length = s.length ∧ ∀ j < s.length, f t[j]! = g s[j]! := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => List.ext_getElem (by simpa) fun j h1 h2 => ?_⟩
  · have a : t.length = s.length := by simpa using congrArg List.length h
    refine ⟨a, fun j hj => ?_⟩
    have := congrArg (·[j]?) h
    simpa [getElem!_pos t j (by omega), getElem!_pos s j hj, hj, a] using this
  · rw [List.length_map] at h1 h2
    simpa [getElem!_pos t j h1, getElem!_pos s j h2] using e j h2
theorem bit_ofBits {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) : bit (BitVec.ofNat n (Nat.ofBits fun i => x i = 1)).toNat i = x i := by
  rw [BitVec.toNat_ofNat, bit_mod, if_pos i.2, bit, Nat.testBit_ofBits_lt _ _ i.2]
  generalize x _ = c; revert c; decide
theorem vec_ext {n : ℕ} {a b : BitVec n} (h : ∀ i : Fin n, bit a.toNat i = bit b.toNat i) : a = b :=
  BitVec.eq_of_getLsbD_eq fun i l => bit_inj.1 (h ⟨i, l⟩)
end VrfRefine.Vole
