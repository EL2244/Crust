import Mod2Mod3.Cubes.Basic
import Shared.Cryptography.Noise.Circuits

/-! # Circuits for arithmetic modulo 3

Operations on residues are looked up in tables of constant size. -/

namespace Mod2Mod3
open Complexity Cryptography

variable {α : Type} [Bits α] {n s t : ℕ}

/-- The ring operations take 72 gates each. The library builds sums and products of matrices from them. -/
theorem ringCirc_F3 : RingCirc F3 72 := by simpa using ringCirc_table F3

/-- So does any other operation on two residues. -/
theorem hasCirc_op₃ (op : F3 → F3 → F3) {f g : α → F3} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => op (f x) (g x)) (s + t + 72) :=
  HasCirc.comp₂ ((HasCirc.table fun p : F3 × F3 => op p.1 p.2).mono (by simp)) hf hg

theorem hasCirc_character {κ x : α → Str n} (hκ : IsProj κ) (hx : IsProj x) :
    HasCirc (fun w => character (κ w) (x w)) (2 * n + 10) :=
  ((HasCirc.table fun b : F2 => (if b = 0 then 1 else -1 : F3)).comp
    (ringCirc_F2.dotProduct (s := 0) (t := 0) hκ.hasCirc hx.hasCirc)).mono (by simp [add_comm])

end Mod2Mod3
