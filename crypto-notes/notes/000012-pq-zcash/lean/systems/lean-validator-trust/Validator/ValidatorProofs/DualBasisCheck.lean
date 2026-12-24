import Validator.ValidatorProofs.Const
/-! TF with its dual DB: trace(DB j * TF i) = δ_ij, checked by kernel computation in four blocks of 32. -/
open Finset Polynomial Module
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator
def dchk (o : ℕ) : Bool := (List.range 32).all fun j => (List.range 128).all fun i =>
  let x := F.mulN (gN DBN (o + j)) (gN TFN i); (x.testBit 121 ^^ x.testBit 127) == decide (i = o + j)
theorem d0 : dchk 0 = true := by decide +kernel
theorem d1 : dchk 32 = true := by decide +kernel
theorem d2 : dchk 64 = true := by decide +kernel
theorem d3 : dchk 96 = true := by decide +kernel
theorem db_dual (j i : Fin 128) : Algebra.trace F2 F (DB[j.1]! * TF[i.1]!) = if i = j then 1 else 0 := by
  rw [trace2, ← F.bit_toNat, ← F.bit_toNat, F.toNat_mul, DB, TF, arr_get, arr_get]
  obtain ⟨o, k, h, l, e⟩ : ∃ o k, dchk o = true ∧ k < 32 ∧ j.1 = o + k := by
    have := j.2
    rcases (by omega : j.1 / 32 = 0 ∨ j.1 / 32 = 1 ∨ j.1 / 32 = 2 ∨ j.1 / 32 = 3) with a | a | a | a
    exacts [⟨_, j % 32, d0, by omega, by omega⟩, ⟨_, j % 32, d1, by omega, by omega⟩, ⟨_, j % 32, d2, by omega, by omega⟩,
      ⟨_, j % 32, d3, by omega, by omega⟩]
  rw [e, beq_iff_eq.mp (of_all (of_all h l) i.2), ← e]
  simp [b2, Fin.ext_iff]
end ByteValidator
