import Foundations.Prob.Indist

/-! # Known pairs that look uniform

The proofs use the assumption only through relation (8.1) of the paper: below the birthday bound, known pairs look like
a uniform string. `Cipher.KnownPairs` derives it from the assumption. -/

namespace ManyRounds
open Pke

variable {Key X : Type} [Finite Key] [Nonempty Key] [Fintype X] [Nonempty X] [Bits X] {E : Key → X → X} {q q' Z Z' : ℕ}

/-- Relation (8.1), for at most q pairs under any names. -/
structure PairsLookUniform (E : Key → X → X) (q Z : ℕ) : Prop where
  pseudorandom (ι : Type) [Fintype ι] (enough : Fintype.card ι ≤ q) (birthday : 200 * Fintype.card ι ^ 2 ≤ Fintype.card X) :
    (law fun (ω : Key × (ι → X)) i => (ω.2 i, E ω.1 (ω.2 i))) ≈[Z, 7 / 20] unif (ι → X × X)

theorem PairsLookUniform.mono (h : PairsLookUniform E q Z) (hq : q' ≤ q) (hZ : Z' ≤ Z) : PairsLookUniform E q' Z' :=
  ⟨fun ι _ enough birthday => (h.pseudorandom ι (enough.trans hq) birthday).mono hZ le_rfl⟩

end ManyRounds
