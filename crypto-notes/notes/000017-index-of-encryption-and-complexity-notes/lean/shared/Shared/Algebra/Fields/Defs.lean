import Shared.Algebra.Fields.Existence

/-! Mathlib's finite fields, with the instances that let one count and sum over them. `GaloisField p n` has `p ^ n`
elements for `n ≠ 0`, and `GaloisField p 0` has `p`. -/

noncomputable section

namespace GaloisField

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

instance : Fintype (GaloisField p n) := .ofFinite _
instance : DecidableEq (GaloisField p n) := Classical.decEq _

theorem fintype_card (hn : n ≠ 0) : Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]

end GaloisField

namespace FiniteField

variable (K : Type*) [Field K] [Finite K] (n : ℕ)

local instance fact_prime_ringChar : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩

/-- The extension of degree `n` of a finite field `K`. This is Mathlib's `FiniteField.Extension` with the characteristic
filled in. A degree of zero is read as one. -/
def ExtensionOfDegree : Type := Extension K (ringChar K) (n - 1 + 1)

instance : Field (ExtensionOfDegree K n) := inferInstanceAs (Field (Extension K _ _))
instance : Algebra K (ExtensionOfDegree K n) := inferInstanceAs (Algebra K (Extension K (ringChar K) (n - 1 + 1)))
instance : Fintype (ExtensionOfDegree K n) := .ofFinite (Extension K _ _)
instance : DecidableEq (ExtensionOfDegree K n) := Classical.decEq _
instance : Inhabited (ExtensionOfDegree K n) := ⟨0⟩
instance (p : ℕ) [CharP K p] : CharP (ExtensionOfDegree K n) p :=
  charP_of_injective_algebraMap (algebraMap K _).injective p

variable {n}

theorem finrank_extensionOfDegree (hn : n ≠ 0) : Module.finrank K (ExtensionOfDegree K n) = n :=
  (finrank_extension K (ringChar K) (n - 1 + 1)).trans (by omega)

theorem card_extension [Fintype K] (hn : n ≠ 0) : Fintype.card (ExtensionOfDegree K n) = Fintype.card K ^ n := by
  rw [Module.card_eq_pow_finrank (K := K), finrank_extensionOfDegree K hn]

end FiniteField
