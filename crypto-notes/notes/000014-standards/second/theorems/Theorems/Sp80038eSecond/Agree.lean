import Theorems.Sp80038e
import Theorems.Sp80038eSecond

/-! # SP 800-38E: the two texts agree -/
namespace Standards.Sp80038eSecond.Agree

theorem possible (len : Nat) : Sp80038e.PossibleLength len ↔ ∃ l : Length, l.bits = len :=
  ⟨fun h => ⟨_, congrArg Subtype.val (Length.equiv.right_inv ⟨len, h⟩)⟩, fun ⟨l, e⟩ => e ▸ (Length.equiv l).2⟩

theorem allowed (l : Length) : Sp80038e.PermittedLength l.bits ↔ l.Allowed := by
  rw [Sp80038e.PermittedLength, Length.Allowed, Length.blocks_eq, ceilDiv]; omega

/-- The number of bits in a key. -/
def size : Key → Nat
  | .XTS_AES_128 K => K.toList.length
  | .XTS_AES_256 K => K.toList.length

theorem key (len : Nat) : Sp80038e.KeySize len ↔ ∃ K, size K = len :=
  ⟨by rintro (rfl | rfl); exacts [⟨.XTS_AES_128 (zeros _), Vector.length_toList⟩, ⟨.XTS_AES_256 (zeros _), Vector.length_toList⟩],
    by rintro ⟨K | K, rfl⟩ <;> simp [size, Sp80038e.KeySize]⟩

variable {k r : Nat}

/-- The same blocks in the form of the library. -/
def blocks (C : Stealing k r) : Sp80038a.Blocks 128 (k + 1 + 1) r :=
  ⟨C.leading.push C.lastComplete, C.partialBlock, by have := C.proper; omega⟩

theorem blocks_surjective (h : r < 128) : Function.Surjective (blocks (k := k) (r := r)) := by
  rintro ⟨complete, last, sizes⟩
  obtain ⟨leading, x, rfl⟩ := Vector.exists_push (xs := (complete : Vector _ (k + 1)))
  exact ⟨⟨leading, x, last, sizes.2.1, h⟩, rfl⟩

theorem standard (C : Stealing k r) : (blocks C).toBits.toList = C.standard.toList := by
  simp [blocks, Sp80038a.Blocks.toBits, Stealing.standard, Vector.flatten_push, Vector.toList_cast, -Vector.append_assoc]

theorem alternative (C : Stealing k r) (h) : (Sp80038e.alternative (blocks C) h).toList = C.alternative.toList := by
  have : first k (C.leading.push C.lastComplete).toList = C.leading := Vector.toList_inj.1 (by simp [Vector.toList_push])
  simp [blocks, Sp80038e.alternative, Stealing.alternative, this, Vector.toList_cast, -Vector.append_assoc]

end Standards.Sp80038eSecond.Agree
