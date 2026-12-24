import DegreeFalls.MinRank.Statements
import DegreeFalls.Regularity.Counting
import DegreeFalls.SecondExample.Reg

/-!
# The regularity that defeats every guess (Section 11)

Section 11.1 deduces the theorems on MinRank from the property `WithstandsGuessing` of the bilinear parts, and
Section 11.2 shows that almost all forms have it.
-/

namespace DegreeFalls.MinRank
open Finset

variable {M K r : ℕ}

/-- The bilinear parts of the Kipnis–Shamir equations: the first `r` columns of the matrices. -/
def bilinearParts (h : r ≤ M) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) : Bilinears M K r :=
  fun i p => T p.1 i (Fin.castLE h p.2)

/-- The down-set `𝒟(w)` of the bidegrees that are affordable after `w` variables are guessed. -/
def cheap (K r θ w : ℕ) : Set (ℕ × ℕ) :=
  {d | d.1 + d.2 ≤ 1 ∨ 2 ^ w * (monomialsUpTo (K - w) d.1 * monomialsUpTo (r - w) d.2) ^ 2 < 2 ^ θ}

theorem isLowerSet_cheap (K r θ w : ℕ) : IsLowerSet (cheap K r θ w) := fun _ _ le =>
  Or.imp (Nat.add_le_add le.1 le.2).trans <| Nat.lt_of_le_of_lt <| Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_left (Nat.mul_le_mul (monomialsUpTo_mono le_rfl le.1) (monomialsUpTo_mono le_rfl le.2)) 2

/-- The bidegree `(a, b)` is *good* for the down-set `E`: the bidegrees up to `(a, b)` outside `E` are covered by a
corner `[k, a] × [l, b]`, the columns to its left and the rows beneath it, and `holds k' a' l' b'` is true for each of
these rectangles `[k', a'] × [l', b']` or a smaller one. A smaller rectangle asks for more. Unlike the paper, we ask
this of the empty rectangles too. -/
def IsGood (holds : ℕ → ℕ → ℕ → ℕ → Prop) (E : Set (ℕ × ℕ)) (a b : ℕ) : Prop :=
  ∃ k l, k ≤ a ∧ (k, l) ∉ E ∧ holds k a l b ∧ (∀ i < k, ∃ l', (i, l') ∉ E ∧ holds i i l' b) ∧
    ∀ j < l, j ≤ b → ∃ k', (k', j) ∉ E ∧ holds k' a j j

/-- Whichever `w` variables are guessed first, leaving `X` and `Y`, and whichever `w' < θ` are guessed in all, leaving
`X'` and `Y'`, every bidegree that is affordable after the first guess is good for those affordable after the second. -/
def WithstandsGuessing (θ : ℕ) (f : Bilinears M K r) : Prop :=
  ∀ (w w' : ℕ) (X X' : Finset (Fin K)) (Y Y' : Finset (Fin r)), w ≤ w' → w' < θ → X' ⊆ X → Y' ⊆ Y →
    K + r ≤ #X + #Y + w → K + r ≤ #X' + #Y' + w' →
    ∀ a b, (a, b) ∈ cheap K r θ w → IsGood (Reg f X X' Y Y') (cheap K r θ w') a b

end DegreeFalls.MinRank
