import AffineExtractors.Fields.Basic
import AffineExtractors.Sources
import AffineExtractors.Statements
import Shared.Complexity.PolyTime.Search.Field
import Shared.LinearAlgebra.Logb

/-!
# Strings and fields in polynomial time

Running times are proved in the calculus of the shared library. `PTime e f` says that `f a` is computed in polynomial
time from the code `e a`, and `PField e 𝕃` says the same of the arithmetic of the field `𝕃 a`. The tactic `polytime`
follows the shape of a definition.
-/

namespace AffineExtractors

open Complexity

variable {α : Type*} {e : α → Tree} {l m : α → ℕ} {y : ∀ a, BitString (l a)}

@[ptime] theorem ptime_resize (hm : PTime e m) (hy : PTime e y) : PTime e fun a => resize (m a) (y a) := by
  show PTime e fun a (i : Fin (m a)) => orZero (y a) i
  polytime

/-- There are about `n⁶` strings of `χ` bits. -/
theorem ptime_two_pow_chi (hl : PTime e l) : PTime e fun a => 2 ^ chi (l a) :=
  .powNat (.const 2) (by polytime) <| (show PTime e fun a => (2 * (l a + 1)) ^ 6 by polytime).pbound.of_le fun a => by
    rw [chi, pow_mul']
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 (l a).le_succ)).trans
      (Nat.pow_clog_lt_mul one_lt_two (by omega)).le) 6

/-- The shared library's computed extensions of `𝔽₂` are binary fields. -/
theorem exists_binaryField (F : ComputedExtension e (fun _ => 𝔽₂) m) :
    ∃ 𝕃 : ∀ a, BinaryField (m a), PField e fun a => 𝕃 a := by
  obtain @⟨L, _, _, _, coded, bits, enc_eq, arithmetic⟩ := F
  obtain rfl : coded = fun a => .comap (bits a) (bits a).injective := funext fun a => by
    have := funext (enc_eq a)
    generalize coded a = code at this
    cases code
    cases this
    rfl
  exact ⟨fun a => ⟨L a, (bits a).symm⟩, arithmetic⟩

end AffineExtractors
