import BranchingTimeSpace.Shoup.Arithmetic
import Shared.Algebra.Fields.Subfields
import Shared.Algebra.Fields.Existence

/-!
# Reading the degree of a polynomial from a root

The degree of an irreducible binary polynomial is the number of squarings after which a root comes back to itself. Every
degree in the construction is worked out in this way.
-/

namespace BranchingTimeSpace.Shoup

open Polynomial

structure IrreducibleOfDegree (f : Poly) (n : ℕ) : Prop where
  irreducible : Irreducible f
  degree : f.natDegree = n

variable {L : Type} [Field L] [Algebra Bit L] {f : Poly} {x : L}

theorem exists_root (hf : Irreducible f) : ∃ x : AlgebraicClosure Bit, aeval x f = 0 :=
  IsAlgClosed.exists_aeval_eq_zero _ f (degree_pos_of_irreducible hf).ne'

theorem pow_two_pow_eq_self_iff (hf : Irreducible f) (root : aeval x f = 0) (n : ℕ) : x ^ 2 ^ n = x ↔ f.natDegree ∣ n := by
  have := FiniteField.pow_card_pow_eq_self_iff_of_aeval_eq_zero hf root n
  rwa [ZMod.card] at this

/-- If `x` comes back only after multiples of `d` squarings, a nonzero polynomial of degree at most `d` with the root `x`
has to be its minimal polynomial. -/
theorem irreducibleOfDegree_of_root {d : ℕ} (hf : f ≠ 0) (root : aeval x f = 0) (le : f.natDegree ≤ d)
    (period : ∀ n, x ^ 2 ^ n = x → d ∣ n) : IrreducibleOfDegree f d := by
  have integral : IsIntegral Bit x := ⟨f, monic_of_ne_zero hf, root⟩
  have irreducible := minpoly.irreducible integral
  have ge : d ≤ (minpoly Bit x).natDegree := Nat.le_of_dvd irreducible.natDegree_pos
    (period _ ((pow_two_pow_eq_self_iff irreducible (minpoly.aeval Bit x) _).2 dvd_rfl))
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic integral) (monic_of_ne_zero hf) (minpoly.dvd Bit x root) (le.trans ge)
  exact ⟨irreducible, le.antisymm ge⟩

end BranchingTimeSpace.Shoup
