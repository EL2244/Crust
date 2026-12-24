import Shared.Cryptography.Definitions.Encodings

/-! # Small integer coefficients -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

/-- An integer between `-K` and `K`. -/
@[ext] structure Coeff (K : ℕ) : Type where
  val : ℤ
  bounded : -K ≤ val ∧ val ≤ K

/-- A circuit writes the coefficient `x` as the number `x + K`, in binary. -/
instance {K : ℕ} : Bits (Coeff K) :=
  bitsOfInjective (Y := Fin (2 * K + 1)) (fun x => ⟨(x.val + K).toNat, by have := x.bounded; omega⟩) fun x y h =>
    Coeff.ext (by have := x.bounded; have := y.bounded; have := Fin.mk.inj h; omega)

/-- The combination `⟨x, a⟩` of the numbers `a` with the coefficients `x`. -/
def combination {ι R : Type} [Fintype ι] [Ring R] {K : ℕ} (x : ι → Coeff K) (a : ι → R) : R := ∑ i, (x i).val * a i

end NumberPartitioning
