import Superlinear.Levels.Generators
import Shared.Complexity.LinearSize.Spielman

/-! # The codes behind the generators (Lemma 18.2, Step 1)

The paper takes tensor powers of a random code. They lose a constant factor for each power, which it can afford. Here we
take Spielman's codes from the library, which lose one constant factor in all. -/

namespace Superlinear.Recursion
open Complexity Filter

theorem eventually_goodCodes : ∀ᶠ L in atTop, GoodCodes L := by
  obtain ⟨C, -, spielman⟩ := exists_linearSize_code
  refine eventually_atTop.2 ⟨C, fun L large x pos => ?_⟩
  have long : C * x ≤ L * x := Nat.mul_le_mul_right x large
  -- The library builds whole families of codes in polynomial time. We ask for a family with one member.
  obtain ⟨V, -, circuit, distance⟩ :=
    spielman (e := (enc : Unit → _)) (.const x) (.const x) (.const (L * x)) fun _ => ⟨pos, le_rfl, long⟩
  exact ⟨V (), (circuit.hasCirc ()).mono long, distance ()⟩

end Superlinear.Recursion
