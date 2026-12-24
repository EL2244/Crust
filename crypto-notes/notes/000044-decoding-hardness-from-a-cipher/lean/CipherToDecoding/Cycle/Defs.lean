import CipherToDecoding.Programs.Defs

/-!
# Cycles of masks

Each masking key `k` has a secret sparse vector `Φ k` of features. It is used once for each value `q` of some carried
information, on a batch of ciphertexts that belongs to `q`. Selecting the mask `(k, q)` leaves the term `Φ k ⊗ q`, and a
selection `X` of masks leaves `X (Φ ⊗ 1)`. A cycle hides a further combination of features under each mask, in such a
way that for one sparse `X` everything cancels (Section 4.2).

The paper draws new batches for each block of the cycle. Here all blocks share them, so that the blocks need not be
named.
-/

namespace CipherToDecoding
open Complexity Kronecker Matrix

/-- The matrices `N` of Section 4.2. What is hidden under a mask may depend on a public text and on the keys of higher
rank. -/
structure Cycle (Key F Text : Type) [Finite F] [Bits Text] where
  /-- The values `q` of the carried information. -/
  Carried : Type
  [fintype : Fintype Carried]
  [decidableEq : DecidableEq Carried]
  [nonempty : Nonempty Carried]
  rank : Key → ℕ
  /-- The features that are hidden under each mask, given the vectors `Φ` and the text. -/
  cancel : Matrix Key F F2 → Text → Matrix (Key × Carried) (F × Carried) F2
  /-- A linear form that shows the solution to be non-zero. -/
  one : Key × Carried → F2
  affine : ∀ Φ i, IsAffine fun text => cancel Φ text i
  later : ∀ Φ Φ' text i, (∀ k, rank i.1 < rank k → Φ k = Φ' k) → cancel Φ text i = cancel Φ' text i

attribute [instance] Cycle.fintype Cycle.decidableEq Cycle.nonempty

variable {Key F Text : Type} [Finite F] [Bits Text]

instance : Nonempty (Cycle Key F Text) :=
  ⟨Unit, fun _ => 0, fun _ _ => 0, 0, fun _ _ => .const _, fun _ _ _ _ _ => rfl⟩

/-- The cycle closes: under some selection of at most `w` masks, all leftover terms cancel. -/
def Cycle.Closes [Fintype Key] (C : Cycle Key F Text) (Φ : Matrix Key F F2) (text : Text) (w : ℕ) : Prop :=
  ∃ X, hammingNorm X ≤ w ∧ X ⬝ᵥ C.one = 1 ∧ X ᵥ* (Φ ⊗ₖ (1 : Matrix C.Carried C.Carried F2) + C.cancel Φ text) = 0

end CipherToDecoding
