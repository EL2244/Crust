import Vrf.Lattice.Statement
/-! # Pins: the clauses of Theorem 4 and the claim of completeness, written out -/
noncomputable section
namespace Vrf.Lattice.Witness
open Claims

/-- Theorem 4 has four clauses at each modulus: simulation, pseudorandomness, and the lifts of the reductions and of the tests. -/
theorem theorem4Clauses : Theorem4 ↔
    Moduli fun S _ root last => S.Secrecy root last ∧ S.Pseudorandom root last ∧ S.Lifts ∧ Step6.TestLifts S.P := Iff.rfl

/-- Completeness bounds the chance of a gap at every input and every rnd. -/
theorem completeEverywhere (P : Params) (e : ℕ) : Complete P e ↔
    ∀ rule, Precise P rule → ∀ x rnd, (scheme P rule).gapAt (rom P) x rnd ≤ 1 / 2 ^ e := Iff.rfl

end Vrf.Lattice.Witness
