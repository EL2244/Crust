import Mod2Mod3.Definitions
import Shared.Cryptography.Spaces

/-! # Sparse functions and cubes

The only structure of the mod-2/mod-3 function that the proof of circular security uses is that it is a short sum of signs.
We call such functions sparse. -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {n a : ℕ}

@[simp high] theorem len_F3 : len F3 = 2 := len_zmod.trans (by norm_num)

/-- The character x ↦ (-1)^⟨κ, x⟩, with its values read modulo 3. -/
def character (κ : Str n) : AddChar (Str n) F3 where
  toFun x := if κ ⬝ᵥ x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [dotProduct_add]
    generalize κ ⬝ᵥ x = b, κ ⬝ᵥ y = b'
    decide +revert

theorem character_apply (κ x : Str n) : character κ x = if κ ⬝ᵥ x = 0 then 1 else -1 := rfl

theorem character_ne_zero (κ x : Str n) : character κ x ≠ 0 := ((character κ).val_isUnit x).ne_zero

/-- f is a combination of at most r characters. -/
def Sparse (r : ℕ) (f : Str n → F3) : Prop :=
  ∃ (S : Finset (Str n)) (α : Str n → F3), #S ≤ r ∧ ∀ x, f x = ∑ κ ∈ S, α κ * character κ x

/-- The corner u of the cube with the directions z. -/
def corner (z : Fin a → Str n) (u : Str a) : Str n := ∑ i, u i • z i

/-- The alternating sum of values that are attached to the corners of a cube. -/
def altSum (φ : Str a → F3) : F3 := ∑ u, character (fun _ => 1) u * φ u

/-- The alternating sum of f over the cube with the directions z, placed at x. -/
def cubeSum (f : Str n → F3) (z : Fin a → Str n) (x : Str n) : F3 := altSum fun u => f (x + corner z u)

/-- The directions z are zero-sum for f: the alternating sum vanishes wherever the cube is placed. -/
def ZeroSum (f : Str n → F3) (z : Fin a → Str n) : Prop := ∀ x, cubeSum f z x = 0

instance (f : Str n → F3) (z : Fin a → Str n) : Decidable (ZeroSum f z) := Fintype.decidableForallFintype

/-- The hidden bit for the directions z. It answers the question whether they are zero-sum. -/
def answer (f : Str n → F3) (z : Fin a → Str n) : F2 := if ZeroSum f z then 1 else 0

end Mod2Mod3
